module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2606_03429.SpinModels
import Mathlib.FieldTheory.Finiteness

/-!
# Gauge Transformations of $q$-State Spin Models and Reduced Representations

This module formalizes Sections 4.1–4.4 and Appendix C (Appendices C.1–C.3) of Aaron De Clercq,
Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`). Sections 4.5–4.7 are formalized in `ModelSymmetries.lean`.

## Main declarations

* `basisMatrix`, `linearIndependent_iff_isUnit_basisMatrix`, `GaugeTransform`: matrix
  representation of an $n$-tuple of spin operators and characterization of $n$ linearly
  independent operators as elements of $\mathrm{GL}_n(\mathbb{Z}/q\mathbb{Z})$.
* `gtColor`, `gtColor_apply_eq_colorDot`, `spinState_gtColor_apply`, `gtColorEquiv`,
  `gtColorLinearEquiv`, `gaugeTransformMulEquivLinearEquiv`, `gaugeTransformMulEquivAddAut`:
  gauge transformations on color states and spin states, bijectivity, and the group isomorphism
  $\mathcal{G}_q(n) \cong \mathrm{Aut}((\mathbb{Z}/q\mathbb{Z})^n)$.
* `numGaugeTransformsFormula`, `numGaugeTransformsFormula_prime`, `card_gaugeTransform_prime`,
  `card_gaugeTransform_prime_pow`, `card_gaugeTransform_eq_numGaugeTransformsFormula`,
  `card_gaugeTransform_four_one`: exact counting formulas for $|\mathcal{G}_q(n)|$ for prime $q$,
  prime powers $q = p^m$, and general composite $q \ge 1$.
* `gtDataset`, `matrix_of_gtDataset`, `datasetStateCount_gtDataset`, `gtOpVec`,
  `colorDot_gtColor_gtOpVec`, `spinOp_gtOpVec_gtColor`, `gtModel`, `gtParam`,
  `complexEnergy_gtModel`, `complexHamiltonian_gtModel`, `modelMatrix`, `modelMatrix_gtOpVec`,
  `gtOpVec_neg`, `fig4_gt_example_verified`: gauge transformations of datasets, operators,
  interaction models, parameters, reduced models, and the $q = 3, n = 3$ hypergraph example.

## Source correspondence

* Section 4.1 & Appendix C.1 (`def:independent:operators:bis`, `def:GT`, `def:GT:matrix`,
  `def:GT:inverse`, `eq:nb_GT`, `eq:nb_GT:q-non-prime`, `app:GT:counting`): `basisMatrix`,
  `linearIndependent_iff_isUnit_basisMatrix`, `GaugeTransform`, `gtColor`,
  `gtColor_apply_eq_colorDot`, `spinState_gtColor_apply`, `gtColorEquiv`, `gtColorLinearEquiv`,
  `gaugeTransformMulEquivLinearEquiv`, `numGaugeTransformsFormula`, `card_gaugeTransform_prime`,
  `card_gaugeTransform_prime_pow`, `card_gaugeTransform_eq_numGaugeTransformsFormula`,
  `card_gaugeTransform_four_one`.
* Section 4.2 (`def:GT:matrix:D`): `gtDataset`, `matrix_of_gtDataset`,
  `datasetStateCount_gtDataset`, `empiricalProb_gtDataset`.
* Section 4.3 & Appendix C.2 (`def:GT:Op`, `def:GT_M`, `def:model:matrix-representation`,
  `eq:model:matrix-representation`, `eq:GT:model:matrix`, `App:GT`): `gtOpVec`,
  `colorDot_gtColor_gtOpVec`, `spinOp_gtOpVec_gtColor`, `spinOp_gtOpVec`, `gtModel`, `gtParam`,
  `complexEnergy_gtModel`, `complexHamiltonian_gtModel`, `modelMatrix`, `modelMatrix_gtOpVec`,
  `card_gtModel`.
* Section 4.4 & Appendix C.3 (`def:reducedrep`, `ppty:GT:cc-op`, `eq:exFig:GT:M`, `eq:exFig:GT:T`,
  `eq:exFig:GT:M1`, `App:M_r`): `gtOpVec_neg`, `gtModel_reduced_union`, `gtModel_selfConj_filter`,
  `gtModel_nonSelfConj_filter`, `fig4_gt_example_verified`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 4.1: Gauge transformations as changes of spin representation -/

/-- The $n \times n$ matrix representation $\boldsymbol{T}_{\boldsymbol{b}} =
(\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_n)$ of an $n$-tuple of interaction vectors
$\boldsymbol{b}$, whose $j$-th column is the vector
$\boldsymbol{b}_j \in (\mathbb{Z}/q\mathbb{Z})^n$. -/
def basisMatrix {q n : ℕ} (b : Fin n → InteractionVec q n) :
    Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i j ↦ b j i

theorem basisMatrix_def {q n : ℕ} (b : Fin n → InteractionVec q n) :
    basisMatrix b = Matrix.of fun i j ↦ b j i := by rfl

@[simp] theorem basisMatrix_apply {q n : ℕ} (b : Fin n → InteractionVec q n) (i j : Fin n) :
    basisMatrix b i j = b j i := by rfl

/-- Matrix-vector multiplication by `basisMatrix b` computes the $\mathbb{Z}/q\mathbb{Z}$-linear
combination of the columns $b_1, \dots, b_n$. -/
theorem mulVec_basisMatrix {q n : ℕ} (b : Fin n → InteractionVec q n) (r : Fin n → ZMod q) :
    Matrix.mulVec (basisMatrix b) r = ∑ j : Fin n, r j • b j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, basisMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- An $n$-tuple of interaction vectors $\boldsymbol{b} = (\boldsymbol{\mu}_1, \dots,
\boldsymbol{\mu}_n)$ in $(\mathbb{Z}/q\mathbb{Z})^n$ is linearly independent over
$\mathbb{Z}/q\mathbb{Z}$ if and only if its column matrix $\boldsymbol{T}_{\boldsymbol{b}}$ is
invertible (`IsUnit`). -/
theorem linearIndependent_iff_isUnit_basisMatrix {q n : ℕ} [NeZero q]
    (b : Fin n → InteractionVec q n) :
    LinearIndependent (ZMod q) b ↔ IsUnit (basisMatrix b) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli
    have hinj : Function.Injective (Matrix.mulVec (basisMatrix b)) := by
      intro x y hxy
      have hsub : Matrix.mulVec (basisMatrix b) (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      rw [mulVec_basisMatrix] at hsub
      ext j; exact sub_eq_zero.mp (hli (x - y) hsub j)
    have hsurj : Function.Surjective (Matrix.mulVec (basisMatrix b)) :=
      Finite.injective_iff_surjective.mp hinj
    choose v hv using fun k : Fin n ↦ hsurj (Pi.single k 1)
    let N : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun j k ↦ v k j
    have hMN : basisMatrix b * N = 1 := by
      ext i k
      change Matrix.mulVec (basisMatrix b) (v k) i = (1 : Matrix (Fin n) (Fin n) (ZMod q)) i k
      rw [hv k, Matrix.one_apply, Pi.single_apply]
    have hNM : N * basisMatrix b = 1 := by
      ext j k
      have hcol : Matrix.mulVec (basisMatrix b) (fun i ↦ (N * basisMatrix b) i k) =
          Matrix.mulVec (basisMatrix b) (fun i ↦ (1 : Matrix (Fin n) (Fin n) (ZMod q)) i k) := by
        ext i
        have h1 : Matrix.mulVec (basisMatrix b) (fun m ↦ (N * basisMatrix b) m k) i =
            ((basisMatrix b * (N * basisMatrix b)) : Matrix (Fin n) (Fin n) (ZMod q)) i k := rfl
        have h2 : Matrix.mulVec (basisMatrix b)
            (fun m ↦ (1 : Matrix (Fin n) (Fin n) (ZMod q)) m k) i =
            ((basisMatrix b * 1) : Matrix (Fin n) (Fin n) (ZMod q)) i k := rfl
        rw [h1, h2, ← mul_assoc, hMN, one_mul, mul_one]
      exact congrFun (hinj hcol) j
    exact ⟨⟨basisMatrix b, N, hMN, hNM⟩, rfl⟩
  · rintro ⟨u, hu⟩ r hr j
    have hmul : Matrix.mulVec (↑u : Matrix (Fin n) (Fin n) (ZMod q)) r = 0 := by
      rw [hu, mulVec_basisMatrix, hr]
    have hr0 : r = 0 := by
      calc
        r = Matrix.mulVec (1 : Matrix (Fin n) (Fin n) (ZMod q)) r := (Matrix.one_mulVec r).symm
        _ = Matrix.mulVec ((↑u⁻¹ : Matrix (Fin n) (Fin n) (ZMod q)) * ↑u) r := by
          rw [Units.inv_mul]
        _ = Matrix.mulVec (↑u⁻¹ : Matrix (Fin n) (Fin n) (ZMod q))
              (Matrix.mulVec (↑u : Matrix (Fin n) (Fin n) (ZMod q)) r) := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    rw [hr0, Pi.zero_apply]

/-- The group $\mathcal{G}_q(n) = \mathrm{GL}_n(\mathbb{Z}/q\mathbb{Z})$ of gauge transformations
of an $n$-variable $q$-state spin system. -/
abbrev GaugeTransform (q n : ℕ) : Type := Matrix.GeneralLinearGroup (Fin n) (ZMod q)

/-- The action of a gauge transformation $\boldsymbol{T} \in \mathcal{G}_q(n)$ on a discrete color
state $\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n$, given in row-vector convention by
$\boldsymbol{\alpha}' = \boldsymbol{\alpha}\boldsymbol{T}$. -/
def gtColor {q n : ℕ} (T : GaugeTransform q n) (α : ColorState q n) : ColorState q n :=
  Matrix.vecMul α T.1

theorem gtColor_def {q n : ℕ} (T : GaugeTransform q n) (α : ColorState q n) :
    gtColor T α = Matrix.vecMul α T.1 := by rfl

/-- Componentwise expression for a gauge-transformed color state: $\alpha_j' =
\boldsymbol{\alpha} \cdot \boldsymbol{\mu}_j$, where $\boldsymbol{\mu}_j$ is the $j$-th column of
$\boldsymbol{T}$. -/
theorem gtColor_apply_eq_colorDot {q n : ℕ} (T : GaugeTransform q n) (α : ColorState q n)
    (j : Fin n) : gtColor T α j = colorDot α (fun i ↦ T.1 i j) := by
  rw [gtColor_def, colorDot_def]; rfl

/-- Under a gauge transformation $\boldsymbol{T}$, the $j$-th transformed planar spin variable
$s_j'$ equals the spin operator $\phi^{\boldsymbol{\mu}_j}(\boldsymbol{\alpha})$ indexed by the
$j$-th column of $\boldsymbol{T}$. -/
theorem spinState_gtColor_apply {q n : ℕ} (T : GaugeTransform q n) (α : ColorState q n)
    (j : Fin n) : spinState (gtColor T α) j = spinOp (fun i ↦ T.1 i j) α := by
  rw [spinState_apply, gtColor_apply_eq_colorDot, spinOp_def]

@[simp] theorem gtColor_one {q n : ℕ} (α : ColorState q n) :
    gtColor (1 : GaugeTransform q n) α = α := Matrix.vecMul_one α

/-- Composition of gauge transformations on color states: applying
$\boldsymbol{T}_1 \boldsymbol{T}_2$ in row-vector convention applies $\boldsymbol{T}_1$ followed
by $\boldsymbol{T}_2$. -/
theorem gtColor_mul {q n : ℕ} (T₁ T₂ : GaugeTransform q n) (α : ColorState q n) :
    gtColor (T₁ * T₂) α = gtColor T₂ (gtColor T₁ α) :=
  (Matrix.vecMul_vecMul α T₁.1 T₂.1).symm

/-- Inverse gauge transformation law: multiplying $\boldsymbol{\alpha}' =
\boldsymbol{\alpha}\boldsymbol{T}$ by $\boldsymbol{T}^{-1}$ recovers $\boldsymbol{\alpha}$. -/
@[simp] theorem gtColor_inv_gtColor {q n : ℕ} (T : GaugeTransform q n) (α : ColorState q n) :
    gtColor T⁻¹ (gtColor T α) = α := by rw [← gtColor_mul, mul_inv_cancel, gtColor_one]

/-- Inverse gauge transformation law: applying $\boldsymbol{T}$ after $\boldsymbol{T}^{-1}$
recovers $\boldsymbol{\alpha}$. -/
@[simp] theorem gtColor_gtColor_inv {q n : ℕ} (T : GaugeTransform q n) (α : ColorState q n) :
    gtColor T (gtColor T⁻¹ α) = α := by rw [← gtColor_mul, inv_mul_cancel, gtColor_one]

@[simp] theorem gtColor_zero {q n : ℕ} (T : GaugeTransform q n) :
    gtColor T (0 : ColorState q n) = 0 := Matrix.zero_vecMul T.1

@[simp] theorem gtColor_add {q n : ℕ} (T : GaugeTransform q n) (α β : ColorState q n) :
    gtColor T (α + β) = gtColor T α + gtColor T β := by
  ext j; simp [gtColor, Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]

@[simp] theorem gtColor_smul {q n : ℕ} (T : GaugeTransform q n) (r : ZMod q)
    (α : ColorState q n) : gtColor T (r • α) = r • gtColor T α :=
  Matrix.smul_vecMul r α T.1

/-- The state-space bijection $\boldsymbol{\alpha} \mapsto \boldsymbol{\alpha}\boldsymbol{T}$
induced by a gauge transformation $\boldsymbol{T} \in \mathcal{G}_q(n)$. -/
def gtColorEquiv {q n : ℕ} (T : GaugeTransform q n) : ColorState q n ≃ ColorState q n where
  toFun := gtColor T
  invFun := gtColor T⁻¹
  left_inv := gtColor_inv_gtColor T
  right_inv := gtColor_gtColor_inv T

@[simp] theorem gtColorEquiv_apply {q n : ℕ} (T : GaugeTransform q n) (α : ColorState q n) :
    gtColorEquiv T α = gtColor T α := by rfl

@[simp] theorem gtColorEquiv_symm {q n : ℕ} (T : GaugeTransform q n) :
    (gtColorEquiv T).symm = gtColorEquiv T⁻¹ := by rfl

theorem gtColor_injective {q n : ℕ} (T : GaugeTransform q n) :
    Function.Injective (gtColor T) := (gtColorEquiv T).injective

theorem gtColor_bijective {q n : ℕ} (T : GaugeTransform q n) :
    Function.Bijective (gtColor T) := (gtColorEquiv T).bijective

/-- The $\mathbb{Z}/q\mathbb{Z}$-linear automorphism of the color state space
$(\mathbb{Z}/q\mathbb{Z})^n$ induced by a gauge transformation $\boldsymbol{T}$. -/
def gtColorLinearEquiv {q n : ℕ} (T : GaugeTransform q n) :
    ColorState q n ≃ₗ[ZMod q] ColorState q n where
  toEquiv := gtColorEquiv T
  map_add' := gtColor_add T
  map_smul' := gtColor_smul T

@[simp] theorem gtColorLinearEquiv_apply {q n : ℕ} (T : GaugeTransform q n)
    (α : ColorState q n) : gtColorLinearEquiv T α = gtColor T α := by rfl

@[simp] theorem gtColorLinearEquiv_symm {q n : ℕ} (T : GaugeTransform q n) :
    (gtColorLinearEquiv T).symm = gtColorLinearEquiv T⁻¹ := by rfl

/-- The group isomorphism between $(\mathcal{G}_q(n))^{\mathrm{op}}$ and the group of
$\mathbb{Z}/q\mathbb{Z}$-linear automorphisms of the state space $(\mathbb{Z}/q\mathbb{Z})^n$
given by the row-vector gauge action $\boldsymbol{\alpha} \mapsto
\boldsymbol{\alpha}\boldsymbol{T}$. -/
def gaugeTransformMulEquivLinearEquiv {q n : ℕ} :
    (GaugeTransform q n)ᵐᵒᵖ ≃* (ColorState q n ≃ₗ[ZMod q] ColorState q n) where
  toFun T := gtColorLinearEquiv T.unop
  invFun e := MulOpposite.op
    { val := Matrix.of fun i j ↦ e (Pi.single i 1) j
      inv := Matrix.of fun i j ↦ e.symm (Pi.single i 1) j
      val_inv := by
        ext i j
        change (∑ k : Fin n, e (Pi.single i 1) k * e.symm (Pi.single k 1) j) = _
        have hdecomp : e (Pi.single i 1) = ∑ k : Fin n, e (Pi.single i 1) k • Pi.single k 1 := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have happly : e.symm (e (Pi.single i 1)) j =
            ∑ k : Fin n, e (Pi.single i 1) k * e.symm (Pi.single k 1) j := by
          conv_lhs => rw [hdecomp]
          rw [map_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [e.symm.map_smul, Pi.smul_apply, smul_eq_mul]
        rw [← happly, e.symm_apply_apply, Matrix.one_apply, Pi.single_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      inv_val := by
        ext i j
        change (∑ k : Fin n, e.symm (Pi.single i 1) k * e (Pi.single k 1) j) = _
        have hdecomp : e.symm (Pi.single i 1) =
            ∑ k : Fin n, e.symm (Pi.single i 1) k • Pi.single k 1 := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have happly : e (e.symm (Pi.single i 1)) j =
            ∑ k : Fin n, e.symm (Pi.single i 1) k * e (Pi.single k 1) j := by
          conv_lhs => rw [hdecomp]
          rw [map_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [e.map_smul, Pi.smul_apply, smul_eq_mul]
        rw [← happly, e.apply_symm_apply, Matrix.one_apply, Pi.single_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm] }
  left_inv T := by
    apply MulOpposite.unop_injective; ext i j
    change gtColor T.unop (Pi.single i 1) j = T.unop.1 i j
    simp [gtColor, Matrix.vecMul, dotProduct, Pi.single_apply]
  right_inv e := by
    ext α j
    change (∑ i : Fin n, α i * e (Pi.single i 1) j) = e α j
    have hdecomp : α = ∑ i : Fin n, α i • Pi.single i 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [e.map_smul, Pi.smul_apply, smul_eq_mul]
  map_mul' T₁ T₂ := by ext α j; exact congrFun (gtColor_mul T₂.unop T₁.unop α) j

/-- Every additive automorphism of $(\mathbb{Z}/q\mathbb{Z})^n$ is automatically
$\mathbb{Z}/q\mathbb{Z}$-linear, giving a canonical group isomorphism between
$\mathbb{Z}/q\mathbb{Z}$-linear automorphisms and the additive automorphism group
$\mathrm{Aut}((\mathbb{Z}/q\mathbb{Z})^n)$. -/
def linearEquivMulEquivAddAut {q n : ℕ} [NeZero q] :
    (ColorState q n ≃ₗ[ZMod q] ColorState q n) ≃*
      Multiplicative (AddAut (ColorState q n)) where
  toFun e := Multiplicative.ofAdd e.toAddEquiv
  invFun e :=
    { toAddEquiv := Multiplicative.toAdd e
      map_smul' := fun r α ↦ by
        have hr : (r.val : ZMod q) = r := ZMod.natCast_zmod_val r
        have hnsmul : ∀ (k : ℕ) (x : ColorState q n), (k : ZMod q) • x = k • x := by
          intro k x; ext j; simp [nsmul_eq_mul]
        rw [RingHom.id_apply, ← hr, hnsmul, hnsmul]
        exact map_nsmul (Multiplicative.toAdd e) r.val α }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def gaugeTransformToMulOpposite {q n : ℕ} :
    GaugeTransform q n ≃* (GaugeTransform q n)ᵐᵒᵖ where
  toFun T := MulOpposite.op T⁻¹
  invFun T := T.unop⁻¹
  left_inv T := inv_inv T
  right_inv T := MulOpposite.unop_injective (inv_inv T.unop)
  map_mul' T₁ T₂ := MulOpposite.unop_injective (mul_inv_rev T₁ T₂)

/-- The group of gauge transformations $\mathcal{G}_q(n)$ is isomorphic to the automorphism group
$\mathrm{Aut}((\mathbb{Z}/q\mathbb{Z})^n)$ of the color state space $(\mathbb{Z}/q\mathbb{Z})^n$. -/
def gaugeTransformMulEquivAddAut {q n : ℕ} [NeZero q] :
    GaugeTransform q n ≃* Multiplicative (AddAut (ColorState q n)) :=
  gaugeTransformToMulOpposite.trans
    (gaugeTransformMulEquivLinearEquiv.trans linearEquivMulEquivAddAut)

/-! ### Section 4.1 & Appendix C.1: Total number of gauge transformations -/

/-- Exact counting formula for the number of gauge transformations $|\mathcal{G}_q(n)|$ for
arbitrary $q \ge 1$ with prime factorization $q = \prod_{k=1}^K p_k^{m_k}$:
$|\mathcal{G}_q(n)| = \prod_{k=1}^K p_k^{(m_k - 1)n^2} \prod_{i=0}^{n-1} (p_k^n - p_k^i)$. -/
def numGaugeTransformsFormula (q n : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors,
    p ^ ((q.factorization p - 1) * n ^ 2) * ∏ i ∈ Finset.range n, (p ^ n - p ^ i)

theorem numGaugeTransformsFormula_def (q n : ℕ) :
    numGaugeTransformsFormula q n =
      ∏ p ∈ q.primeFactors,
        p ^ ((q.factorization p - 1) * n ^ 2) * ∏ i ∈ Finset.range n, (p ^ n - p ^ i) := by rfl

/-- For prime $q$, the general counting formula simplifies to
$\prod_{i=0}^{n-1} (q^n - q^i)$. -/
theorem numGaugeTransformsFormula_prime {q : ℕ} (hq : Nat.Prime q) (n : ℕ) :
    numGaugeTransformsFormula q n = ∏ i ∈ Finset.range n, (q ^ n - q ^ i) := by
  unfold numGaugeTransformsFormula
  rw [hq.primeFactors, Finset.prod_singleton, hq.factorization_self]; simp

/-- For prime $q$, the number of gauge transformations of an $n$-spin system is
$|\mathcal{G}_q(n)| = \prod_{i=0}^{n-1} (q^n - q^i)$. -/
theorem card_gaugeTransform_prime (q n : ℕ) [Fact (Nat.Prime q)] :
    Fintype.card (GaugeTransform q n) = ∏ i ∈ Finset.range n, (q ^ n - q ^ i) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field, ZMod.card]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ q ^ n - q ^ i) n

private theorem isUnit_zmod_pow_iff {p m : ℕ} [NeZero p] (hm : 0 < m) (x : ZMod (p ^ m)) :
    IsUnit x ↔ IsUnit (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x) := by
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  have hcast : ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x = (x.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast _ x.val
  rw [hcast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hm]

private theorem isUnit_matrix_zmod_pow_iff {p m n : ℕ} [NeZero p] (hm : 0 < m)
    (M : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) :
    IsUnit M ↔ IsUnit ((ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)).mapMatrix M) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact isUnit_zmod_pow_iff hm M.det

private def zmodPowSplitEquiv {p m : ℕ} [NeZero p] (hm : 0 < m) :
    ZMod (p ^ m) ≃ ZMod p × ZMod (p ^ (m - 1)) where
  toFun x :=
    (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x, ((x.val / p : ℕ) : ZMod (p ^ (m - 1))))
  invFun y := ((y.1.val + p * y.2.val : ℕ) : ZMod (p ^ m))
  left_inv x := by
    have _ : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
    have _ : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero (m - 1) (NeZero.ne p)⟩
    have hpow : p ^ m = p * p ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hcast : ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x = (x.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast _ x.val
    have hval1 : (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x).val = x.val % p := by
      rw [hcast, ZMod.val_natCast]
    have hdiv_lt : x.val / p < p ^ (m - 1) :=
      Nat.div_lt_of_lt_mul (by rw [← hpow]; exact ZMod.val_lt x)
    have hval2 : (((x.val / p : ℕ) : ZMod (p ^ (m - 1)))).val = x.val / p :=
      ZMod.val_natCast_of_lt hdiv_lt
    change (((ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x).val +
      p * (((x.val / p : ℕ) : ZMod (p ^ (m - 1)))).val : ℕ) : ZMod (p ^ m)) = x
    rw [hval1, hval2, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have _ : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
    have _ : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero (m - 1) (NeZero.ne p)⟩
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hpow : p ^ m = p * p ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hy1 : y.1.val < p := ZMod.val_lt y.1
    have hy2 : y.2.val + 1 ≤ p ^ (m - 1) := ZMod.val_lt y.2
    have hlt : y.1.val + p * y.2.val < p ^ m := by
      calc
        y.1.val + p * y.2.val < p + p * y.2.val := Nat.add_lt_add_right hy1 _
        _ = p * (y.2.val + 1) := by ring
        _ ≤ p * p ^ (m - 1) := Nat.mul_le_mul_left p hy2
        _ = p ^ m := hpow.symm
    have hval : (((y.1.val + p * y.2.val : ℕ) : ZMod (p ^ m))).val = y.1.val + p * y.2.val :=
      ZMod.val_natCast_of_lt hlt
    ext
    · change ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
        ((y.1.val + p * y.2.val : ℕ) : ZMod (p ^ m)) = y.1
      rw [map_natCast]; push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · change (((((y.1.val + p * y.2.val : ℕ) : ZMod (p ^ m))).val / p : ℕ) :
        ZMod (p ^ (m - 1))) = y.2
      rw [hval, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_zero_iff.mpr (Or.inr hy1),
        zero_add, ZMod.natCast_zmod_val]

private noncomputable def glEquivIsUnitSubtype (R : Type*) [CommRing R] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R ≃ {M : Matrix (Fin n) (Fin n) R // IsUnit M} where
  toFun g := ⟨g.1, g.isUnit⟩
  invFun M := M.2.unit
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

private def matrixPrimePowSplitEquiv {p m : ℕ} [NeZero p] (hm : 0 < m) (n : ℕ) :
    {M : Matrix (Fin n) (Fin n) (ZMod (p ^ m)) // IsUnit M} ≃
      {M₀ : Matrix (Fin n) (Fin n) (ZMod p) // IsUnit M₀} ×
        Matrix (Fin n) (Fin n) (ZMod (p ^ (m - 1))) where
  toFun M :=
    (⟨Matrix.of fun i j ↦ (zmodPowSplitEquiv hm (M.1 i j)).1,
        (isUnit_matrix_zmod_pow_iff hm M.1).mp M.2⟩,
      Matrix.of fun i j ↦ (zmodPowSplitEquiv hm (M.1 i j)).2)
  invFun P :=
    ⟨Matrix.of fun i j ↦ (zmodPowSplitEquiv hm).symm (P.1.1 i j, P.2 i j), by
      rw [isUnit_matrix_zmod_pow_iff hm]
      have hEq : (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)).mapMatrix
          (Matrix.of fun i j ↦ (zmodPowSplitEquiv hm).symm (P.1.1 i j, P.2 i j)) = P.1.1 := by
        ext i j
        exact congrArg Prod.fst ((zmodPowSplitEquiv hm).apply_symm_apply (P.1.1 i j, P.2 i j))
      rw [hEq]; exact P.1.2⟩
  left_inv M := by ext i j; exact (zmodPowSplitEquiv hm).symm_apply_apply (M.1 i j)
  right_inv P := by
    apply Prod.ext <;> ext i j
    · exact congrArg Prod.fst ((zmodPowSplitEquiv hm).apply_symm_apply (P.1.1 i j, P.2 i j))
    · exact congrArg Prod.snd ((zmodPowSplitEquiv hm).apply_symm_apply (P.1.1 i j, P.2 i j))

private noncomputable def gaugeTransformPrimePowEquiv {p m : ℕ} [NeZero p] (hm : 0 < m) (n : ℕ) :
    GaugeTransform (p ^ m) n ≃
      GaugeTransform p n × Matrix (Fin n) (Fin n) (ZMod (p ^ (m - 1))) :=
  (glEquivIsUnitSubtype (ZMod (p ^ m)) n).trans <|
    (matrixPrimePowSplitEquiv hm n).trans
      (Equiv.prodCongr (glEquivIsUnitSubtype (ZMod p) n).symm (Equiv.refl _))

/-- For any prime power $q = p^m$ with $p$ prime and $m \ge 1$, the number of gauge
transformations of an $n$-spin system is
$|\mathcal{G}_{p^m}(n)| = p^{(m - 1)n^2} \prod_{i=0}^{n-1} (p^n - p^i)$. -/
theorem card_gaugeTransform_prime_pow {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (n : ℕ)
    [NeZero (p ^ m)] :
    Fintype.card (GaugeTransform (p ^ m) n) =
      p ^ ((m - 1) * n ^ 2) * ∏ i ∈ Finset.range n, (p ^ n - p ^ i) := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero (m - 1) hp.ne_zero⟩
  rw [Fintype.card_congr (gaugeTransformPrimePowEquiv hm n), Fintype.card_prod,
    card_gaugeTransform_prime p n, mul_comm]
  congr 1
  rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul, sq]

private def matrixProdRingEquiv (R S : Type*) [Semiring R] [Semiring S] (n : ℕ) :
    Matrix (Fin n) (Fin n) (R × S) ≃+*
      Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) S where
  toFun M := (Matrix.of fun i j ↦ (M i j).1, Matrix.of fun i j ↦ (M i j).2)
  invFun P := Matrix.of fun i j ↦ (P.1 i j, P.2 i j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' M N := by ext i j <;> simp [Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum]
  map_add' _ _ := rfl

private def unitsProdEquiv (A B : Type*) [Monoid A] [Monoid B] : (A × B)ˣ ≃ Aˣ × Bˣ where
  toFun u := (⟨u.1.1, u.2.1, congrArg Prod.fst u.3, congrArg Prod.fst u.4⟩,
    ⟨u.1.2, u.2.2, congrArg Prod.snd u.3, congrArg Prod.snd u.4⟩)
  invFun p := ⟨(p.1.1, p.2.1), (p.1.2, p.2.2), Prod.ext p.1.3 p.2.3, Prod.ext p.1.4 p.2.4⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def gaugeTransformChineseRemainderEquiv {a b : ℕ} (hab : a.Coprime b) (n : ℕ) :
    GaugeTransform (a * b) n ≃ GaugeTransform a n × GaugeTransform b n :=
  ((Units.mapEquiv
    ((ZMod.chineseRemainder hab).mapMatrix.trans
      (matrixProdRingEquiv (ZMod a) (ZMod b) n)).toMulEquiv).toEquiv).trans
    (unitsProdEquiv (Matrix (Fin n) (Fin n) (ZMod a)) (Matrix (Fin n) (Fin n) (ZMod b)))

/-- For any $q \ge 1$ and $n \ge 0$, the total number of gauge transformations
$|\mathcal{G}_q(n)|$ is given by the prime-factorization formula
`numGaugeTransformsFormula q n` (Appendix C.1). -/
theorem card_gaugeTransform_eq_numGaugeTransformsFormula (q n : ℕ) [NeZero q] :
    Fintype.card (GaugeTransform q n) = numGaugeTransformsFormula q n := by
  rw [← Nat.card_eq_fintype_card]
  have hmult : ∀ x y : ℕ, x.Coprime y →
      Nat.card (GaugeTransform (x * y) n) =
        Nat.card (GaugeTransform x n) * Nat.card (GaugeTransform y n) :=
    fun x y hxy ↦ by rw [Nat.card_congr (gaugeTransformChineseRemainderEquiv hxy n), Nat.card_prod]
  have hone : Nat.card (GaugeTransform 1 n) = 1 := by
    have _ : Subsingleton (GaugeTransform 1 n) :=
      ⟨fun a b ↦ Units.ext (Matrix.ext fun i j ↦ Subsingleton.elim (a.1 i j) (b.1 i j))⟩
    have _ : Unique (GaugeTransform 1 n) := uniqueOfSubsingleton (1 : GaugeTransform 1 n)
    exact Nat.card_unique
  rw [Nat.multiplicative_factorization (fun m ↦ Nat.card (GaugeTransform m n)) hmult hone
    (NeZero.ne q)]
  unfold numGaugeTransformsFormula
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < q.factorization p :=
    hprime.factorization_pos_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_primeFactors hp)
  let _ : NeZero (p ^ q.factorization p) := ⟨pow_ne_zero (q.factorization p) hprime.ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  exact card_gaugeTransform_prime_pow hprime hpos n

/-- Benchmark check from the text: for $q = 4$ and $n = 1$ spin variable, the number of gauge
transformations is $|\mathcal{G}_4(1)| = 2$ (corresponding to $\mu \in \{1, 3\}$, since $\mu = 2$
satisfies $2\mu \equiv 0 \pmod 4$). -/
theorem card_gaugeTransform_four_one : Fintype.card (GaugeTransform 4 1) = 2 := by
  have h4 := card_gaugeTransform_prime_pow Nat.prime_two (by decide : 0 < 2) 1
  simpa using h4

/-! ### Section 4.2: Gauge transformations of discrete datasets -/

/-- The gauge transformation of a dataset $\boldsymbol{D} : \mathrm{Fin}\,N \to
(\mathbb{Z}/q\mathbb{Z})^n$ of $N$ observed color states, obtained by transforming each
datapoint $\boldsymbol{\alpha}^{(i)} \mapsto \boldsymbol{\alpha}^{(i)}\boldsymbol{T}$. -/
def gtDataset {q n N : ℕ} (T : GaugeTransform q n) (D : Fin N → ColorState q n) :
    Fin N → ColorState q n := fun i ↦ gtColor T (D i)

theorem gtDataset_def {q n N : ℕ} (T : GaugeTransform q n) (D : Fin N → ColorState q n) :
    gtDataset T D = fun i ↦ gtColor T (D i) := by rfl

@[simp] theorem gtDataset_apply {q n N : ℕ} (T : GaugeTransform q n)
    (D : Fin N → ColorState q n) (i : Fin N) : gtDataset T D i = gtColor T (D i) := by rfl

/-- Matrix representation of a gauge-transformed dataset:
$\boldsymbol{D}' = \boldsymbol{D}\boldsymbol{T}$. -/
theorem matrix_of_gtDataset {q n N : ℕ} (T : GaugeTransform q n)
    (D : Fin N → ColorState q n) : Matrix.of (gtDataset T D) = Matrix.of D * T.1 := by
  ext i j; rfl

/-- The empirical occurrence count of a color state $\boldsymbol{\alpha}$ in a dataset
$\boldsymbol{D}$ of $N$ observations. -/
def datasetStateCount {q n N : ℕ} (D : Fin N → ColorState q n) (α : ColorState q n) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ D i = α).card

theorem datasetStateCount_def {q n N : ℕ} (D : Fin N → ColorState q n) (α : ColorState q n) :
    datasetStateCount D α = (Finset.univ.filter fun i : Fin N ↦ D i = α).card := by rfl

/-- The empirical frequency (empirical probability distribution) of a color state
$\boldsymbol{\alpha}$ in a dataset $\boldsymbol{D}$ of $N$ observations. -/
noncomputable def empiricalProb {q n N : ℕ} (D : Fin N → ColorState q n)
    (α : ColorState q n) : ℝ := (datasetStateCount D α : ℝ) / (N : ℝ)

theorem empiricalProb_def {q n N : ℕ} (D : Fin N → ColorState q n) (α : ColorState q n) :
    empiricalProb D α = (datasetStateCount D α : ℝ) / (N : ℝ) := by rfl

/-- A gauge transformation permutes the state occurrences without loss of information: the count
of $\boldsymbol{\alpha}' = \boldsymbol{\alpha}\boldsymbol{T}$ in $\boldsymbol{D}' =
\boldsymbol{D}\boldsymbol{T}$ equals the count of $\boldsymbol{\alpha}$ in $\boldsymbol{D}$. -/
@[simp] theorem datasetStateCount_gtDataset {q n N : ℕ} (T : GaugeTransform q n)
    (D : Fin N → ColorState q n) (α : ColorState q n) :
    datasetStateCount (gtDataset T D) (gtColor T α) = datasetStateCount D α := by
  unfold datasetStateCount; congr 1; ext i; simp [(gtColor_injective T).eq_iff]

/-- Equivariance of the empirical probability distribution under a gauge transformation of the
dataset. -/
@[simp] theorem empiricalProb_gtDataset {q n N : ℕ} (T : GaugeTransform q n)
    (D : Fin N → ColorState q n) (α : ColorState q n) :
    empiricalProb (gtDataset T D) (gtColor T α) = empiricalProb D α := by simp [empiricalProb]

/-! ### Section 4.3 & Appendix C.2: Gauge transformations of spin operators and spin models -/

/-- The gauge transformation of an interaction vector $\boldsymbol{\mu} \in
(\mathbb{Z}/q\mathbb{Z})^n$ under $\boldsymbol{T} \in \mathcal{G}_q(n)$, given in column-vector
convention by $\boldsymbol{\mu}' = \boldsymbol{T}^{-1}\boldsymbol{\mu}$. -/
def gtOpVec {q n : ℕ} (T : GaugeTransform q n) (μ : InteractionVec q n) : InteractionVec q n :=
  Matrix.mulVec (↑T⁻¹ : Matrix (Fin n) (Fin n) (ZMod q)) μ

theorem gtOpVec_def {q n : ℕ} (T : GaugeTransform q n) (μ : InteractionVec q n) :
    gtOpVec T μ = Matrix.mulVec (↑T⁻¹ : Matrix (Fin n) (Fin n) (ZMod q)) μ := by rfl

@[simp] theorem gtOpVec_one {q n : ℕ} (μ : InteractionVec q n) :
    gtOpVec (1 : GaugeTransform q n) μ = μ := by simp [gtOpVec]

theorem gtOpVec_mul {q n : ℕ} (T₁ T₂ : GaugeTransform q n) (μ : InteractionVec q n) :
    gtOpVec (T₁ * T₂) μ = gtOpVec T₂ (gtOpVec T₁ μ) := by
  unfold gtOpVec; rw [mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]

@[simp] theorem gtOpVec_inv_gtOpVec {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) : gtOpVec T⁻¹ (gtOpVec T μ) = μ := by
  rw [← gtOpVec_mul, mul_inv_cancel, gtOpVec_one]

@[simp] theorem gtOpVec_gtOpVec_inv {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) : gtOpVec T (gtOpVec T⁻¹ μ) = μ := by
  rw [← gtOpVec_mul, inv_mul_cancel, gtOpVec_one]

@[simp] theorem gtOpVec_zero {q n : ℕ} (T : GaugeTransform q n) :
    gtOpVec T (0 : InteractionVec q n) = 0 := Matrix.mulVec_zero _

@[simp] theorem gtOpVec_add {q n : ℕ} (T : GaugeTransform q n)
    (μ ν : InteractionVec q n) : gtOpVec T (μ + ν) = gtOpVec T μ + gtOpVec T ν :=
  Matrix.mulVec_add _ μ ν

/-- Conjugate operators $(\boldsymbol{\mu}, -\boldsymbol{\mu})$ stay conjugate under a gauge
transformation: $\mathcal{T}[-\boldsymbol{\mu}] = -\mathcal{T}[\boldsymbol{\mu}]$
(Appendix C.3). -/
@[simp] theorem gtOpVec_neg {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) : gtOpVec T (-μ) = -gtOpVec T μ := by
  ext i; simp [gtOpVec, Matrix.mulVec, dotProduct]

@[simp] theorem gtOpVec_smul {q n : ℕ} (T : GaugeTransform q n) (r : ZMod q)
    (μ : InteractionVec q n) : gtOpVec T (r • μ) = r • gtOpVec T μ :=
  Matrix.mulVec_smul _ r μ

/-- The $\mathbb{Z}/q\mathbb{Z}$-linear automorphism of interaction-vector space
$(\mathbb{Z}/q\mathbb{Z})^n$ given by $\boldsymbol{\mu} \mapsto
\boldsymbol{T}^{-1}\boldsymbol{\mu}$. -/
def gtOpVecLinearEquiv {q n : ℕ} (T : GaugeTransform q n) :
    InteractionVec q n ≃ₗ[ZMod q] InteractionVec q n where
  toFun := gtOpVec T
  invFun := gtOpVec T⁻¹
  left_inv := gtOpVec_inv_gtOpVec T
  right_inv := gtOpVec_gtOpVec_inv T
  map_add' := gtOpVec_add T
  map_smul' := gtOpVec_smul T

@[simp] theorem gtOpVecLinearEquiv_apply {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) : gtOpVecLinearEquiv T μ = gtOpVec T μ := by rfl

theorem gtOpVec_injective {q n : ℕ} (T : GaugeTransform q n) :
    Function.Injective (gtOpVec T) := (gtOpVecLinearEquiv T).injective

theorem gtOpVec_bijective {q n : ℕ} (T : GaugeTransform q n) :
    Function.Bijective (gtOpVec T) := (gtOpVecLinearEquiv T).bijective

/-- Fundamental duality identity between the color-state gauge action
$\boldsymbol{\alpha}' = \boldsymbol{\alpha}\boldsymbol{T}$ and the operator gauge action
$\boldsymbol{\mu}' = \boldsymbol{T}^{-1}\boldsymbol{\mu}$:
$\boldsymbol{\alpha}' \cdot \boldsymbol{\mu}' = \boldsymbol{\alpha} \cdot \boldsymbol{\mu}$. -/
@[simp] theorem colorDot_gtColor_gtOpVec {q n : ℕ} (T : GaugeTransform q n)
    (α : ColorState q n) (μ : InteractionVec q n) :
    colorDot (gtColor T α) (gtOpVec T μ) = colorDot α μ := by
  have hdot : ∀ x y : Fin n → ZMod q, colorDot x y = dotProduct x y := fun x y ↦ colorDot_def x y
  rw [hdot, hdot, gtColor_def, gtOpVec_def, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Units.mul_inv, Matrix.vecMul_one]

/-- Duality relation $\boldsymbol{\alpha}' \cdot (\boldsymbol{T}^{-1}\boldsymbol{\mu}) =
(\boldsymbol{\alpha}' \boldsymbol{T}^{-1}) \cdot \boldsymbol{\mu}$. -/
theorem colorDot_gtOpVec {q n : ℕ} (T : GaugeTransform q n)
    (α' : ColorState q n) (μ : InteractionVec q n) :
    colorDot α' (gtOpVec T μ) = colorDot (gtColor T⁻¹ α') μ := by
  conv_lhs => rw [← gtColor_gtColor_inv T α']
  exact colorDot_gtColor_gtOpVec T (gtColor T⁻¹ α') μ

/-- Invariance of complex spin operator values under simultaneous gauge transformation of the
operator and the state: $\phi^{\boldsymbol{T}^{-1}\boldsymbol{\mu}}(\boldsymbol{\alpha}
\boldsymbol{T}) = \phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
@[simp] theorem spinOp_gtOpVec_gtColor {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) (α : ColorState q n) :
    spinOp (gtOpVec T μ) (gtColor T α) = spinOp μ α := by
  rw [spinOp_def, spinOp_def, colorDot_gtColor_gtOpVec]

/-- The transformed spin operator $\mathcal{T}_{\boldsymbol{b}}[\phi^{\boldsymbol{\mu}}]
(\boldsymbol{\alpha}') = \phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}'\boldsymbol{T}^{-1})$ is the
spin operator $\phi^{\boldsymbol{T}^{-1}\boldsymbol{\mu}}(\boldsymbol{\alpha}')$. -/
theorem spinOp_gtOpVec {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) (α' : ColorState q n) :
    spinOp (gtOpVec T μ) α' = spinOp μ (gtColor T⁻¹ α') := by
  rw [spinOp_def, spinOp_def, colorDot_gtOpVec]

@[simp] theorem realSpinOpCos_gtOpVec_gtColor {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) (α : ColorState q n) :
    realSpinOpCos (gtOpVec T μ) (gtColor T α) = realSpinOpCos μ α := by
  rw [realSpinOpCos_def, realSpinOpCos_def, spinOp_gtOpVec_gtColor]

@[simp] theorem realSpinOpSin_gtOpVec_gtColor {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) (α : ColorState q n) :
    realSpinOpSin (gtOpVec T μ) (gtColor T α) = realSpinOpSin μ α := by
  rw [realSpinOpSin_def, realSpinOpSin_def, spinOp_gtOpVec_gtColor]

/-- The gauge-transformed spin model $\mathcal{M}' = \mathcal{T}[\mathcal{M}] =
\{\boldsymbol{T}^{-1}\boldsymbol{\mu} \mid \boldsymbol{\mu} \in \mathcal{M}\}$. -/
def gtModel {q n : ℕ} (T : GaugeTransform q n) (M : Finset (InteractionVec q n)) :
    Finset (InteractionVec q n) := M.image (gtOpVec T)

theorem gtModel_def {q n : ℕ} (T : GaugeTransform q n) (M : Finset (InteractionVec q n)) :
    gtModel T M = M.image (gtOpVec T) := by rfl

@[simp] theorem mem_gtModel_iff {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (μ' : InteractionVec q n) :
    μ' ∈ gtModel T M ↔ gtOpVec T⁻¹ μ' ∈ M := by
  rw [gtModel_def, Finset.mem_image]
  exact ⟨fun ⟨μ, hμ, h⟩ ↦ by simpa [← h] using hμ,
    fun h ↦ ⟨gtOpVec T⁻¹ μ', h, gtOpVec_gtOpVec_inv T μ'⟩⟩

theorem gtOpVec_mem_gtModel_iff {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (μ : InteractionVec q n) :
    gtOpVec T μ ∈ gtModel T M ↔ μ ∈ M := by simp

@[simp] theorem gtModel_one {q n : ℕ} (M : Finset (InteractionVec q n)) :
    gtModel (1 : GaugeTransform q n) M = M := by ext μ; simp

theorem gtModel_mul {q n : ℕ} (T₁ T₂ : GaugeTransform q n) (M : Finset (InteractionVec q n)) :
    gtModel (T₁ * T₂) M = gtModel T₂ (gtModel T₁ M) := by ext μ; simp [gtOpVec_mul]

@[simp] theorem gtModel_inv_gtModel {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) : gtModel T⁻¹ (gtModel T M) = M := by
  rw [← gtModel_mul, mul_inv_cancel, gtModel_one]

@[simp] theorem gtModel_gtModel_inv {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) : gtModel T (gtModel T⁻¹ M) = M := by
  rw [← gtModel_mul, inv_mul_cancel, gtModel_one]

/-- The number of operators $|\mathcal{M}|$ in a spin model is invariant under any gauge
transformation. -/
@[simp] theorem card_gtModel {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) : (gtModel T M).card = M.card :=
  Finset.card_image_of_injective M (gtOpVec_injective T)

/-- The gauge-transformed parameter assignment $\boldsymbol{g}' = \mathcal{T}[\boldsymbol{g}]$
defined by $g'_{\boldsymbol{\mu}'} = g_{\boldsymbol{T}\boldsymbol{\mu}'}$ so that
$g'_{\boldsymbol{T}^{-1}\boldsymbol{\mu}} = g_{\boldsymbol{\mu}}$. -/
def gtParam {q n : ℕ} (T : GaugeTransform q n) (g : InteractionVec q n → ℂ) :
    InteractionVec q n → ℂ := fun μ' ↦ g (gtOpVec T⁻¹ μ')

theorem gtParam_def {q n : ℕ} (T : GaugeTransform q n) (g : InteractionVec q n → ℂ) :
    gtParam T g = fun μ' ↦ g (gtOpVec T⁻¹ μ') := by rfl

/-- The transformed parameter on the transformed operator $\boldsymbol{\mu}' =
\boldsymbol{T}^{-1}\boldsymbol{\mu}$ equals the original parameter $g_{\boldsymbol{\mu}}$. -/
@[simp] theorem gtParam_gtOpVec {q n : ℕ} (T : GaugeTransform q n)
    (g : InteractionVec q n → ℂ) (μ : InteractionVec q n) :
    gtParam T g (gtOpVec T μ) = g μ := by unfold gtParam; rw [gtOpVec_inv_gtOpVec]

@[simp] theorem gtParam_one {q n : ℕ} (g : InteractionVec q n → ℂ) :
    gtParam (1 : GaugeTransform q n) g = g := by ext μ; simp [gtParam]

theorem gtParam_mul {q n : ℕ} (T₁ T₂ : GaugeTransform q n) (g : InteractionVec q n → ℂ) :
    gtParam (T₁ * T₂) g = gtParam T₂ (gtParam T₁ g) := by
  ext μ; simp [gtParam, mul_inv_rev, gtOpVec_mul]

@[simp] theorem gtParam_inv_gtParam {q n : ℕ} (T : GaugeTransform q n)
    (g : InteractionVec q n → ℂ) : gtParam T⁻¹ (gtParam T g) = g := by
  rw [← gtParam_mul, mul_inv_cancel, gtParam_one]

/-- Under a gauge transformation, the complex energy (log-weight) of state $\boldsymbol{\alpha}$ in
model $(\mathcal{M}, \boldsymbol{g})$ equals the complex energy of state
$\boldsymbol{\alpha}' = \boldsymbol{\alpha}\boldsymbol{T}$ in the transformed model
$(\mathcal{T}[\mathcal{M}], \mathcal{T}[\boldsymbol{g}])$ (Appendix C.2). -/
@[simp] theorem complexEnergy_gtModel {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    complexEnergy (gtModel T M) (gtParam T g) (gtColor T α) = complexEnergy M g α := by
  rw [complexEnergy_def, complexEnergy_def, gtModel_def,
    Finset.sum_image fun _ _ _ _ h ↦ gtOpVec_injective T h]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [gtParam_gtOpVec, spinOp_gtOpVec_gtColor]

/-- Gauge transformation law for the complex Hamiltonian:
$H(\boldsymbol{\alpha}\boldsymbol{T} \mid \mathcal{T}[\mathcal{M}], \mathcal{T}[\boldsymbol{g}]) =
H(\boldsymbol{\alpha} \mid \mathcal{M}, \boldsymbol{g})$. -/
@[simp] theorem complexHamiltonian_gtModel {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    complexHamiltonian (gtModel T M) (gtParam T g) (gtColor T α) =
      complexHamiltonian M g α := by
  rw [complexHamiltonian_def, complexHamiltonian_def, complexEnergy_gtModel]

/-- Gauge transformation law for the real energy (log-weight):
$\mathrm{Re}[H(\boldsymbol{\alpha}\boldsymbol{T} \mid \mathcal{T}[\mathcal{M}],
\mathcal{T}[\boldsymbol{g}])] = \mathrm{Re}[H(\boldsymbol{\alpha} \mid \mathcal{M},
\boldsymbol{g})]$. -/
@[simp] theorem realEnergy_gtModel {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    realEnergy (gtModel T M) (gtParam T g) (gtColor T α) = realEnergy M g α := by
  rw [realEnergy_def, realEnergy_def, complexEnergy_gtModel]

/-- The $n \times K$ matrix representation $\boldsymbol{M} = (\boldsymbol{\mu}_1, \dots,
\boldsymbol{\mu}_K)$ of an indexed spin model with $K$ operators, whose $k$-th column is the
interaction vector $\boldsymbol{\mu}_k \in (\mathbb{Z}/q\mathbb{Z})^n$. -/
def modelMatrix {q n K : ℕ} (μ : Fin K → InteractionVec q n) :
    Matrix (Fin n) (Fin K) (ZMod q) := Matrix.of fun i k ↦ μ k i

theorem modelMatrix_def {q n K : ℕ} (μ : Fin K → InteractionVec q n) :
    modelMatrix μ = Matrix.of fun i k ↦ μ k i := by rfl

@[simp] theorem modelMatrix_apply {q n K : ℕ} (μ : Fin K → InteractionVec q n)
    (i : Fin n) (k : Fin K) : modelMatrix μ i k = μ k i := by rfl

/-- Matrix representation of a gauge-transformed spin model:
$\boldsymbol{M}' = \boldsymbol{T}^{-1}\boldsymbol{M}$. -/
theorem modelMatrix_gtOpVec {q n K : ℕ} (T : GaugeTransform q n)
    (μ : Fin K → InteractionVec q n) :
    modelMatrix (fun k ↦ gtOpVec T (μ k)) =
      (↑T⁻¹ : Matrix (Fin n) (Fin n) (ZMod q)) * modelMatrix μ := by ext i k; rfl

/-! ### Section 4.4 & Appendix C.3: Reduced representations and conjugate preservation -/

/-- Gauge transformation of the negated (complex-conjugate) operator set:
$\mathcal{T}[\mathcal{M}^*] = (\mathcal{T}[\mathcal{M}])^*$. -/
theorem gtModel_image_neg {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) :
    gtModel T (M.image (-·)) = (gtModel T M).image (-·) := by
  ext μ'; simp only [gtModel_def, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩; exact ⟨gtOpVec T μ, ⟨μ, hμ, rfl⟩, (gtOpVec_neg T μ).symm⟩
  · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩; exact ⟨-μ, ⟨μ, hμ, rfl⟩, gtOpVec_neg T μ⟩

theorem gtModel_union {q n : ℕ} (T : GaugeTransform q n)
    (M₁ M₂ : Finset (InteractionVec q n)) :
    gtModel T (M₁ ∪ M₂) = gtModel T M₁ ∪ gtModel T M₂ := Finset.image_union _ _

/-- For a real-valued spin model $\mathcal{M} = \mathcal{M}_r \cup \mathcal{M}_r^*$ with reduced
representation $\mathcal{M}_r = \mathcal{M}_0 \cup \mathcal{M}_1$, the gauge-transformed model
satisfies $\mathcal{T}[\mathcal{M}] = \mathcal{T}[\mathcal{M}_r] \cup
(\mathcal{T}[\mathcal{M}_r])^*$. -/
theorem gtModel_reduced_union {q n : ℕ} (T : GaugeTransform q n)
    (M_r : Finset (InteractionVec q n)) :
    gtModel T (M_r ∪ M_r.image (-·)) = gtModel T M_r ∪ (gtModel T M_r).image (-·) := by
  rw [gtModel_union, gtModel_image_neg]

/-- An operator $\boldsymbol{\mu}$ is self-conjugate ($-\boldsymbol{\mu} = \boldsymbol{\mu}$) if
and only if its gauge transformation $\mathcal{T}[\boldsymbol{\mu}]$ is self-conjugate
(Appendix C.3). -/
@[simp] theorem neg_gtOpVec_eq_self_iff {q n : ℕ} (T : GaugeTransform q n)
    (μ : InteractionVec q n) : -gtOpVec T μ = gtOpVec T μ ↔ -μ = μ := by
  rw [← gtOpVec_neg, (gtOpVec_injective T).eq_iff]

/-- Gauge transformations map the self-conjugate sub-model $\mathcal{M}_0 =
\{\boldsymbol{\mu} \in \mathcal{M} \mid -\boldsymbol{\mu} = \boldsymbol{\mu}\}$ onto the
self-conjugate sub-model $\mathcal{M}_0'$ of $\mathcal{T}[\mathcal{M}]$ (Appendix C.3). -/
theorem gtModel_selfConj_filter {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) :
    gtModel T (M.filter fun μ ↦ -μ = μ) = (gtModel T M).filter fun μ' ↦ -μ' = μ' := by
  ext μ'; simp only [Finset.mem_filter, mem_gtModel_iff]
  refine and_congr_right fun _ ↦ ?_
  conv_lhs => rw [← neg_gtOpVec_eq_self_iff T (gtOpVec T⁻¹ μ'), gtOpVec_gtOpVec_inv]

/-- Gauge transformations map the non-self-conjugate sub-model $\mathcal{M}_1 \cup \mathcal{M}_1^* =
\{\boldsymbol{\mu} \in \mathcal{M} \mid -\boldsymbol{\mu} \neq \boldsymbol{\mu}\}$ onto the
non-self-conjugate sub-model $\mathcal{M}_1' \cup (\mathcal{M}_1')^*$ of $\mathcal{T}[\mathcal{M}]$
(Appendix C.3). -/
theorem gtModel_nonSelfConj_filter {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) :
    gtModel T (M.filter fun μ ↦ -μ ≠ μ) = (gtModel T M).filter fun μ' ↦ -μ' ≠ μ' := by
  ext μ'; simp only [Finset.mem_filter, mem_gtModel_iff, ne_eq]
  refine and_congr_right fun _ ↦ not_congr ?_
  conv_lhs => rw [← neg_gtOpVec_eq_self_iff T (gtOpVec T⁻¹ μ'), gtOpVec_gtOpVec_inv]

/-- Gauge transformations preserve conjugate-closure of operator sets. -/
theorem IsConjugateClosed.gtModel {q n : ℕ} {M : Finset (InteractionVec q n)}
    (hM : IsConjugateClosed M) (T : GaugeTransform q n) : IsConjugateClosed (gtModel T M) := by
  rw [IsConjugateClosed_def] at hM ⊢
  intro μ' hμ'; rw [mem_gtModel_iff] at hμ' ⊢; rw [gtOpVec_neg]; exact hM _ hμ'

/-- Gauge transformations preserve conjugate symmetry of parameter vectors. -/
theorem IsConjugateParam.gtParam {q n : ℕ} {g : InteractionVec q n → ℂ}
    (hg : IsConjugateParam g) (T : GaugeTransform q n) : IsConjugateParam (gtParam T g) := by
  rw [IsConjugateParam_def] at hg ⊢
  intro μ'; simp [Papers.arxiv_2606_03429.gtParam, gtOpVec_neg, hg]

/-- The $q = 3, n = 3$ gauge transformation matrix $\boldsymbol{T}$ and its inverse
$\boldsymbol{T}^{-1}$ from the 3-spin hypergraph example in Section 4.4. -/
def fig4GT : GaugeTransform 3 3 where
  val := ![![1, 1, 0], ![1, 0, 0], ![0, 2, 1]]
  inv := ![![0, 1, 0], ![1, 2, 0], ![1, 2, 1]]
  val_inv := by decide
  inv_val := by decide

/-- The reduced 5-operator model $\mathcal{M}_1 = (\boldsymbol{\mu}_1, \boldsymbol{\mu}_3,
\boldsymbol{\mu}_5, \boldsymbol{\mu}_7, \boldsymbol{\mu}_9)$ for $q = 3, n = 3$ from Section 4.4. -/
def fig4ReducedOps : Fin 5 → InteractionVec 3 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 0, 2], ![0, 1, 1]]

theorem fig4ReducedOps_def :
    fig4ReducedOps = ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 0, 2], ![0, 1, 1]] := by rfl

/-- The gauge-transformed reduced 5-operator model $\mathcal{M}_1' = (\boldsymbol{\mu}_1',
\boldsymbol{\mu}_3', \boldsymbol{\mu}_5', \boldsymbol{\mu}_7', \boldsymbol{\mu}_9')$ for
$q = 3, n = 3$ from Section 4.4. -/
def fig4TransformedReducedOps : Fin 5 → InteractionVec 3 3 :=
  ![![0, 1, 1], ![1, 2, 2], ![1, 0, 0], ![0, 1, 0], ![1, 2, 0]]

theorem fig4TransformedReducedOps_def :
    fig4TransformedReducedOps = ![![0, 1, 1], ![1, 2, 2], ![1, 0, 0], ![0, 1, 0], ![1, 2, 0]] := by
  rfl

/-- Verification of the $q = 3, n = 3$ gauge transformation example in Section 4.4:
$\boldsymbol{M}_1' = \boldsymbol{T}^{-1}\boldsymbol{M}_1$, every operator in $\mathcal{M}_1$ is at
most pairwise (order $\le 2$), whereas $\boldsymbol{\mu}_3' = (1, 2, 2)$ in $\mathcal{M}_1'$ is a
3-body interaction (order $3$), demonstrating that interaction order is not invariant under gauge
transformations. -/
theorem fig4_gt_example_verified :
    (∀ k : Fin 5, gtOpVec fig4GT (fig4ReducedOps k) = fig4TransformedReducedOps k) ∧
      modelMatrix fig4TransformedReducedOps =
        (↑fig4GT⁻¹ : Matrix (Fin 3) (Fin 3) (ZMod 3)) * modelMatrix fig4ReducedOps ∧
      (∀ k : Fin 5, interactionOrder (fig4ReducedOps k) ≤ 2) ∧
      interactionOrder (fig4TransformedReducedOps 1) = 3 := by
  simp_rw [interactionOrder_def, interactionSupport_def]; decide

end Papers.arxiv_2606_03429
