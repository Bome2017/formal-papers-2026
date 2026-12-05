module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Monotonicity Property of Non-Archimedean Heat Equation", arXiv:2606.20567,
   https://arxiv.org/abs/2606.20567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Existence

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.RingTheory.Localization.Module

/-!
# Unramified Extension Isometry and Vladimirov--Taibleson Operator Equivalence

For a non-Archimedean local field $K$ with residue cardinality $q = \lvert \kappa_K \rvert$ and a
positive integer $n \ge 1$, let $L / K$ be the unramified extension of degree $n$ inside an
algebraic closure of $K$. Lifting a $\kappa_K$-basis of $\kappa_L$ yields a canonical
$\mathcal{O}_K$-basis of $\mathcal{O}_L$ and hence a $K$-linear isomorphism
$U : L \simeq_K K^n$ satisfying
$$\lvert x \rvert_L = \Bigl(\max_{1 \le j \le n} \lvert (U x)_j \rvert_K\Bigr)^n$$
for all $x \in L$. Under this identification, valuation balls in $L$ correspond to coordinate
boxes in $K^n$, the pushforward of the normalized additive Haar measure on $L$ equals the
$n$-fold product Haar measure on $K^n$, and the $n$-dimensional Vladimirov--Taibleson operator
$D^{\alpha, n}$ on $K^n$ is equivalent to the one-dimensional operator $D_L^{\alpha/n}$ on $L$.

## Main declarations

* `Papers.«arxiv-2606.20567».UnramifiedExtension`: the unramified extension of degree $n$ of $K$
  inside `AlgebraicClosure K`, equipped with scoped non-Archimedean local field and Borel
  structures.
* `Papers.«arxiv-2606.20567».supAbs`: the coordinate sup-norm
  $\lVert y \rVert_{K^n} = \max_{1 \le j \le n} \lvert y_j \rvert_K$ on $K^n$.
* `Papers.«arxiv-2606.20567».unramifiedIntegralBasis`,
  `Papers.«arxiv-2606.20567».unramifiedBasis`,
  `Papers.«arxiv-2606.20567».unramifiedCoordEquiv`,
  `Papers.«arxiv-2606.20567».unramifiedCoordHomeomorph`: canonical integral and field bases of
  $L / K$ lifting a residue basis, and the resulting coordinate linear equivalence and
  homeomorphism $L \simeq K^n$.
* `Papers.«arxiv-2606.20567».normalizedAbsoluteValue_unramified_eq_sup_pow`,
  `Papers.«arxiv-2606.20567».rpow_inv_natCast_normalizedAbsoluteValue_unramified`: the isometric
  norm identity $\lvert x \rvert_L = \lVert U x \rVert_{K^n}^n$ and its $1/n$-th power form.
* `Papers.«arxiv-2606.20567».mem_valuationBall_unramified_iff_supAbs_le`,
  `Papers.«arxiv-2606.20567».bijOn_unramifiedCoordEquiv_valuationBall`,
  `Papers.«arxiv-2606.20567».map_unramifiedCoordEquiv_localAddHaar`: ball correspondence and
  Haar measure preservation.
* `Papers.«arxiv-2606.20567».unramified_vt_operator_eq`: equivalence between $D^{\alpha, n}$ on
  $K^n$ and $D_L^{\alpha/n}$ on $L$.

## Source correspondence

* `monotone-4.tex` (Section 2, Equation (3)):
  - Unramified extension $L / K$ of degree $n$ and residue cardinality $q^n$:
    `UnramifiedExtension`, `natCard_residueField_unramifiedExtension`.
  - Canonical integral basis lifting a residue basis and coordinate isomorphism $U : L \to K^n$:
    `unramifiedIntegralBasis`, `unramifiedBasis`, `unramifiedCoordEquiv`,
    `unramifiedCoordHomeomorph`.
  - Normalized absolute value identity $\lvert x \rvert_L = (\max_j \lvert x_j \rvert_K)^n$:
    `normalizedAbsoluteValue_unramified_eq_sup_pow`,
    `rpow_inv_natCast_normalizedAbsoluteValue_unramified`.
  - Ball correspondence and Haar measure pushforward:
    `mem_valuationBall_unramified_iff_supAbs_le`,
    `bijOn_unramifiedCoordEquiv_valuationBall`,
    `map_unramifiedCoordEquiv_localAddHaar`.
  - Equivalence of $D^{\alpha, n}$ on $K^n$ with $D_L^{\gamma}$ ($\gamma = \alpha / n$) on $L$
    (Equation (3)): `unramified_vt_operator_eq`.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel IsLocalRing
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2606_20567

section UnramifiedSetup

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The unramified extension of degree `n` of a non-Archimedean local field `K` inside its
algebraic closure. -/
noncomputable abbrev UnramifiedExtension (n : ℕ) : Type _ :=
  TauCeti.unramifiedExtension K (AlgebraicClosure K) n

/-- The canonical valuative relation on `UnramifiedExtension K n` induced by the spectral norm. -/
noncomputable scoped instance instValuativeRelUnramifiedExtension (n : ℕ) :
    ValuativeRel (UnramifiedExtension K n) :=
  TauCeti.finiteIntermediateFieldValuativeRel K (AlgebraicClosure K)
    (TauCeti.unramifiedExtension K (AlgebraicClosure K) n)

/-- The canonical spectral-norm topology on `UnramifiedExtension K n`. -/
noncomputable scoped instance instTopologicalSpaceUnramifiedExtension (n : ℕ) :
    TopologicalSpace (UnramifiedExtension K n) :=
  TauCeti.finiteIntermediateFieldTopology K (AlgebraicClosure K)
    (TauCeti.unramifiedExtension K (AlgebraicClosure K) n)

/-- `UnramifiedExtension K n` is a non-Archimedean local field. -/
scoped instance instIsNonarchimedeanLocalFieldUnramifiedExtension (n : ℕ) :
    IsNonarchimedeanLocalField (UnramifiedExtension K n) :=
  TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    (TauCeti.unramifiedExtension K (AlgebraicClosure K) n)

/-- The valuation on `UnramifiedExtension K n` extends the valuation on `K`. -/
scoped instance instValuativeExtensionUnramifiedExtension (n : ℕ) :
    ValuativeExtension K (UnramifiedExtension K n) :=
  TauCeti.finiteIntermediateField_valuativeExtension K (AlgebraicClosure K)
    (TauCeti.unramifiedExtension K (AlgebraicClosure K) n)

/-- `UnramifiedExtension K n` is unramified over `K`. -/
scoped instance instIsUnramifiedUnramifiedExtension (n : ℕ) :
    TauCeti.IsUnramified K (UnramifiedExtension K n) :=
  TauCeti.isUnramified_unramifiedExtension

/-- The Borel measurable space on `UnramifiedExtension K n`. -/
noncomputable scoped instance instMeasurableSpaceUnramifiedExtension (n : ℕ) :
    MeasurableSpace (UnramifiedExtension K n) :=
  borel _

/-- `UnramifiedExtension K n` carries its Borel `σ`-algebra. -/
scoped instance instBorelSpaceUnramifiedExtension (n : ℕ) :
    BorelSpace (UnramifiedExtension K n) :=
  ⟨rfl⟩

end UnramifiedSetup

section SupAbs

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The coordinate sup-norm `‖y‖_{K^n} = \max_{1 \le j \le n} \lvert y_j \rvert_K` on
`Fin n → K` for `n ≥ 1`. -/
noncomputable def supAbs {n : ℕ} [NeZero n] (y : Fin n → K) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun j ↦ (TauCeti.normalizedAbsoluteValue K (y j) : ℝ))

/-- Definitional formula for `supAbs`. -/
theorem supAbs_def {n : ℕ} [NeZero n] (y : Fin n → K) :
    supAbs y = Finset.sup' Finset.univ Finset.univ_nonempty
      (fun j ↦ (TauCeti.normalizedAbsoluteValue K (y j) : ℝ)) :=
  rfl

/-- `supAbs y` is non-negative. -/
theorem supAbs_nonneg {n : ℕ} [NeZero n] (y : Fin n → K) : 0 ≤ supAbs y := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin n))
  exact le_trans (by positivity)
    (Finset.le_sup' (fun j ↦ (TauCeti.normalizedAbsoluteValue K (y j) : ℝ)) (Finset.mem_univ j₀))

/-- Each coordinate's normalized absolute value is bounded by `supAbs y`. -/
theorem normalizedAbsoluteValue_le_supAbs {n : ℕ} [NeZero n] (y : Fin n → K) (j : Fin n) :
    (TauCeti.normalizedAbsoluteValue K (y j) : ℝ) ≤ supAbs y :=
  Finset.le_sup' (fun i ↦ (TauCeti.normalizedAbsoluteValue K (y i) : ℝ)) (Finset.mem_univ j)

/-- `supAbs y` vanishes if and only if `y = 0`. -/
@[simp, grind =]
theorem supAbs_eq_zero_iff {n : ℕ} [NeZero n] {y : Fin n → K} :
    supAbs y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
  · have hle : (TauCeti.normalizedAbsoluteValue K (y j) : ℝ) ≤ 0 :=
      h ▸ normalizedAbsoluteValue_le_supAbs y j
    have heq : (TauCeti.normalizedAbsoluteValue K (y j) : ℝ) = 0 :=
      le_antisymm hle (by positivity)
    exact (TauCeti.normalizedAbsoluteValue K).eq_zero.mp (NNRat.cast_eq_zero.mp heq)
  · subst h
    refine le_antisymm ?_ (supAbs_nonneg 0)
    exact Finset.sup'_le _ _ fun j _ ↦ by simp

/-- `supAbs` is invariant under negation. -/
@[simp, grind =]
theorem supAbs_neg {n : ℕ} [NeZero n] (y : Fin n → K) : supAbs (-y) = supAbs y := by
  have hneg1 : ((TauCeti.normalizedAbsoluteValue K (-1) : ℚ≥0) : ℝ) = 1 := by
    have h0 : 0 ≤ ((TauCeti.normalizedAbsoluteValue K (-1) : ℚ≥0) : ℝ) := by positivity
    have hsq : TauCeti.normalizedAbsoluteValue K (-1) *
        TauCeti.normalizedAbsoluteValue K (-1) = 1 := by
      rw [← map_mul, neg_mul_neg, one_mul, map_one]
    have hsqR : ((TauCeti.normalizedAbsoluteValue K (-1) : ℚ≥0) : ℝ) *
        ((TauCeti.normalizedAbsoluteValue K (-1) : ℚ≥0) : ℝ) = 1 := by
      exact_mod_cast hsq
    nlinarith
  simp only [supAbs_def]
  congr 1
  ext j
  rw [Pi.neg_apply, neg_eq_neg_one_mul, map_mul, NNRat.cast_mul, hneg1, one_mul]

/-- `supAbs` is homogeneous with respect to the normalized absolute value on `K`. -/
theorem supAbs_smul {n : ℕ} [NeZero n] (c : K) (y : Fin n → K) :
    supAbs (c • y) = (TauCeti.normalizedAbsoluteValue K c : ℝ) * supAbs y := by
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n ↦ (TauCeti.normalizedAbsoluteValue K (y j) : ℝ))
  rw [← supAbs_def] at hj_max
  have hc0 : 0 ≤ (TauCeti.normalizedAbsoluteValue K c : ℝ) := by positivity
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, NNRat.cast_mul]
    exact mul_le_mul_of_nonneg_left (normalizedAbsoluteValue_le_supAbs y j) hc0
  · calc (TauCeti.normalizedAbsoluteValue K c : ℝ) * supAbs y
      _ = (TauCeti.normalizedAbsoluteValue K (c * y j_max) : ℝ) := by
          rw [hj_max, map_mul, NNRat.cast_mul]
      _ ≤ supAbs (c • y) := normalizedAbsoluteValue_le_supAbs (c • y) j_max

/-- `supAbs y` equals the coercion to `ℝ` of the `ℚ≥0`-valued `Finset.sup`. -/
theorem supAbs_eq_coe_finset_sup {n : ℕ} [NeZero n] (y : Fin n → K) :
    supAbs y =
      ((Finset.sup Finset.univ (fun j ↦ TauCeti.normalizedAbsoluteValue K (y j)) : ℚ≥0) : ℝ) := by
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n ↦ (TauCeti.normalizedAbsoluteValue K (y j) : ℝ))
  rw [← supAbs_def] at hj_max
  refine le_antisymm ?_ ?_
  · rw [hj_max]
    exact NNRat.cast_le.mpr
      (Finset.le_sup (f := fun j ↦ TauCeti.normalizedAbsoluteValue K (y j))
        (Finset.mem_univ j_max))
  · have hle : Finset.sup Finset.univ (fun j ↦ TauCeti.normalizedAbsoluteValue K (y j)) ≤
        Finset.sup' Finset.univ Finset.univ_nonempty
          (fun j ↦ TauCeti.normalizedAbsoluteValue K (y j)) :=
      Finset.sup_le fun j hj ↦
        Finset.le_sup' (fun i ↦ TauCeti.normalizedAbsoluteValue K (y i)) hj
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin n ↦ TauCeti.normalizedAbsoluteValue K (y j))
    calc ((Finset.sup Finset.univ (fun j ↦ TauCeti.normalizedAbsoluteValue K (y j)) : ℚ≥0) : ℝ)
      _ ≤ ((Finset.sup' Finset.univ Finset.univ_nonempty
            (fun j ↦ TauCeti.normalizedAbsoluteValue K (y j)) : ℚ≥0) : ℝ) :=
          NNRat.cast_le.mpr hle
      _ = (TauCeti.normalizedAbsoluteValue K (y j₀) : ℝ) := by rw [hj₀]
      _ ≤ supAbs y := normalizedAbsoluteValue_le_supAbs y j₀

/-- Membership in `TauCeti.localLatticeBox K n m` in terms of `supAbs`. -/
theorem mem_localLatticeBox_iff_supAbs_le {n : ℕ} [NeZero n] (m : ℤ) (y : Fin n → K) :
    y ∈ TauCeti.localLatticeBox K n m ↔ supAbs y ≤ (Nat.card 𝓀[K] : ℝ) ^ (-m) := by
  rw [TauCeti.mem_localLatticeBox_iff]
  simp only [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le]
  refine ⟨fun h ↦ Finset.sup'_le _ _ fun j _ ↦ ?_, fun h j ↦ ?_⟩
  · have hj := (NNRat.cast_le (K := ℝ)).mpr (h j)
    simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using hj
  · have hj : (TauCeti.normalizedAbsoluteValue K (y j) : ℝ) ≤
        (((Nat.card 𝓀[K] : ℚ≥0) ^ (-m) : ℚ≥0) : ℝ) := by
      rw [NNRat.cast_zpow, NNRat.cast_natCast]
      exact (normalizedAbsoluteValue_le_supAbs y j).trans h
    exact (NNRat.cast_le (K := ℝ)).mp hj

end SupAbs

section BasisAndIsometry

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The residue field of `UnramifiedExtension K n` has degree `n` over `𝓀[K]`. -/
theorem finrank_residueField_unramifiedExtension (n : ℕ) [NeZero n] :
    Module.finrank 𝓀[K] 𝓀[UnramifiedExtension K n] = n := by
  rw [← TauCeti.inertiaDegree_def, TauCeti.IsUnramified.inertiaDegree_eq_finrank,
    TauCeti.finrank_unramifiedExtension (NeZero.ne n)]

/-- The residue field of `UnramifiedExtension K n` has cardinality `q ^ n`, where `q` is the
residue cardinality of `K`. -/
theorem natCard_residueField_unramifiedExtension (n : ℕ) [NeZero n] :
    Nat.card 𝓀[UnramifiedExtension K n] = Nat.card 𝓀[K] ^ n := by
  rw [TauCeti.natCard_residueField K (UnramifiedExtension K n),
    TauCeti.IsUnramified.inertiaDegree_eq_finrank,
    TauCeti.finrank_unramifiedExtension (NeZero.ne n)]

/-- A canonical `𝓀[K]`-basis of `𝓀[UnramifiedExtension K n]` indexed by `Fin n`. -/
noncomputable def unramifiedResidueBasis (n : ℕ) [NeZero n] :
    Module.Basis (Fin n) 𝓀[K] 𝓀[UnramifiedExtension K n] :=
  let b₀ := Module.Free.chooseBasis 𝓀[K] 𝓀[UnramifiedExtension K n]
  b₀.reindex (Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis b₀).symm.trans (finrank_residueField_unramifiedExtension K n)))

/-- A canonical `𝒪[K]`-basis of `𝒪[UnramifiedExtension K n]` lifting
`unramifiedResidueBasis K n`. -/
noncomputable def unramifiedIntegralBasis (n : ℕ) [NeZero n] :
    Module.Basis (Fin n) 𝒪[K] 𝒪[UnramifiedExtension K n] :=
  (TauCeti.IsUnramified.exists_basis_residue_eq (unramifiedResidueBasis K n)).choose

/-- Reducing `unramifiedIntegralBasis K n` modulo the maximal ideal recovers
`unramifiedResidueBasis K n`. -/
@[simp]
theorem residue_unramifiedIntegralBasis (n : ℕ) [NeZero n] (j : Fin n) :
    residue 𝒪[UnramifiedExtension K n] (unramifiedIntegralBasis K n j) =
      unramifiedResidueBasis K n j :=
  (TauCeti.IsUnramified.exists_basis_residue_eq (unramifiedResidueBasis K n)).choose_spec j

private lemma coe_sum_smul_integralBasis {n : ℕ} [NeZero n] (r : Fin n → 𝒪[K]) :
    ((∑ j : Fin n, r j • unramifiedIntegralBasis K n j :
      𝒪[UnramifiedExtension K n]) : UnramifiedExtension K n) =
      ∑ j : Fin n, (r j : K) •
        (unramifiedIntegralBasis K n j : UnramifiedExtension K n) := by
  change (𝒪[UnramifiedExtension K n]).subtype
    (∑ j : Fin n, r j • unramifiedIntegralBasis K n j) = _
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul]
  change ((algebraMap 𝒪[K] 𝒪[UnramifiedExtension K n] (r j) : 𝒪[UnramifiedExtension K n]) :
    UnramifiedExtension K n) * (unramifiedIntegralBasis K n j : UnramifiedExtension K n) = _
  rw [Algebra.smul_def]
  congr 1

/-- Extending scalars from `𝒪[K]` to `K` turns `unramifiedIntegralBasis K n` into a `K`-basis of
`UnramifiedExtension K n`. -/
noncomputable def unramifiedBasis (n : ℕ) [NeZero n] :
    Module.Basis (Fin n) K (UnramifiedExtension K n) :=
  Module.Basis.mk
    (v := fun j ↦ (unramifiedIntegralBasis K n j : UnramifiedExtension K n))
    (by
      classical
      rw [Fintype.linearIndependent_iff]
      intro c hc
      obtain ⟨⟨d, hd⟩, hmult⟩ :=
        IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors 𝒪[K])
          (Finset.univ.image c)
      choose b hb using fun j ↦ hmult (c j) (Finset.mem_image_of_mem c (Finset.mem_univ j))
      have hd0 : (d : K) ≠ 0 := by
        simpa using nonZeroDivisors.ne_zero hd
      have hsum_int : ∑ j : Fin n, b j • unramifiedIntegralBasis K n j = 0 := by
        apply Subtype.ext
        rw [coe_sum_smul_integralBasis K, ZeroMemClass.coe_zero]
        have hterm (j : Fin n) :
            (b j : K) • (unramifiedIntegralBasis K n j : UnramifiedExtension K n) =
            algebraMap K (UnramifiedExtension K n) (d : K) *
              (c j • (unramifiedIntegralBasis K n j : UnramifiedExtension K n)) := by
          have hbj : (b j : K) = (d : K) * c j := hb j
          rw [Algebra.smul_def, hbj, map_mul, Algebra.smul_def, mul_assoc]
        simp_rw [hterm, ← Finset.mul_sum, hc, mul_zero]
      have hb0 := Fintype.linearIndependent_iff.mp
        (unramifiedIntegralBasis K n).linearIndependent b hsum_int
      intro j
      have hmul0 : (d : K) * c j = 0 := by
        have hbj : (b j : K) = (d : K) * c j := hb j
        rw [← hbj, hb0 j, ZeroMemClass.coe_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hd0)
    (by
      intro x _
      obtain ⟨a, ha, hax⟩ :=
        TauCeti.exists_algebraMap_mul_mem_integerRing K (UnramifiedExtension K n) x
      have ha0 : (a : K) ≠ 0 := by
        simpa using ha
      let u : 𝒪[UnramifiedExtension K n] := ⟨algebraMap K (UnramifiedExtension K n) a * x, hax⟩
      have hu : (u : UnramifiedExtension K n) =
          ∑ j : Fin n, ((unramifiedIntegralBasis K n).repr u j : K) •
            (unramifiedIntegralBasis K n j : UnramifiedExtension K n) := by
        conv_lhs => rw [← (unramifiedIntegralBasis K n).sum_repr u]
        exact coe_sum_smul_integralBasis K _
      have hx_eq : x = ∑ j : Fin n,
          ((a : K)⁻¹ * ((unramifiedIntegralBasis K n).repr u j : K)) •
            (unramifiedIntegralBasis K n j : UnramifiedExtension K n) := by
        have h1 : algebraMap K (UnramifiedExtension K n) (a : K)⁻¹ *
            (u : UnramifiedExtension K n) = x := by
          dsimp only [u]
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
        rw [← h1, hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))

/-- The `j`-th element of `unramifiedBasis K n` is the coercion of `unramifiedIntegralBasis K n j`
to `UnramifiedExtension K n`. -/
@[simp]
theorem unramifiedBasis_apply (n : ℕ) [NeZero n] (j : Fin n) :
    unramifiedBasis K n j = (unramifiedIntegralBasis K n j : UnramifiedExtension K n) := by
  dsimp only [unramifiedBasis]
  exact Module.Basis.mk_apply ..

/-- The canonical `K`-linear coordinate equivalence `U : UnramifiedExtension K n ≃ₗ[K] (Fin n → K)`
associated to `unramifiedBasis K n`. -/
noncomputable def unramifiedCoordEquiv (n : ℕ) [NeZero n] :
    UnramifiedExtension K n ≃ₗ[K] (Fin n → K) :=
  (unramifiedBasis K n).equivFun

variable {K}

/-- Reconstructing an element of `UnramifiedExtension K n` from its `unramifiedCoordEquiv`
coordinates. -/
theorem unramifiedCoordEquiv_symm_apply {n : ℕ} [NeZero n] (y : Fin n → K) :
    (unramifiedCoordEquiv K n).symm y =
      ∑ j : Fin n, y j • (unramifiedIntegralBasis K n j : UnramifiedExtension K n) := by
  simp [unramifiedCoordEquiv, Module.Basis.equivFun_symm_apply]

/-- For an integer `a : 𝒪[UnramifiedExtension K n]`, its `unramifiedCoordEquiv` coordinates are
the coercions to `K` of its coordinates in `unramifiedIntegralBasis K n`. -/
theorem unramifiedCoordEquiv_coe_integer {n : ℕ} [NeZero n]
    (a : 𝒪[UnramifiedExtension K n]) (j : Fin n) :
    unramifiedCoordEquiv K n (a : UnramifiedExtension K n) j =
      ((unramifiedIntegralBasis K n).repr a j : K) := by
  have ha : (a : UnramifiedExtension K n) =
      ∑ i : Fin n, ((unramifiedIntegralBasis K n).repr a i : K) •
        (unramifiedIntegralBasis K n i : UnramifiedExtension K n) := by
    conv_lhs => rw [← (unramifiedIntegralBasis K n).sum_repr a]
    exact coe_sum_smul_integralBasis K _
  calc unramifiedCoordEquiv K n (a : UnramifiedExtension K n) j
    _ = unramifiedCoordEquiv K n
          ((unramifiedCoordEquiv K n).symm
            fun i ↦ ((unramifiedIntegralBasis K n).repr a i : K)) j := by
        rw [unramifiedCoordEquiv_symm_apply, ← ha]
    _ = ((unramifiedIntegralBasis K n).repr a j : K) := by
        rw [LinearEquiv.apply_symm_apply]

/-- An element of `UnramifiedExtension K n` is integral if and only if all of its coordinates lie
in `𝒪[K]`. -/
theorem mem_integerBox_unramifiedCoordEquiv_iff {n : ℕ} [NeZero n]
    (x : UnramifiedExtension K n) :
    unramifiedCoordEquiv K n x ∈ TauCeti.integerBox K (Fin n) ↔
      x ∈ 𝒪[UnramifiedExtension K n] := by
  rw [TauCeti.mem_integerBox]
  refine ⟨fun h ↦ ?_, fun hx j ↦ ?_⟩
  · let c : Fin n → 𝒪[K] := fun j ↦ ⟨unramifiedCoordEquiv K n x j, h j⟩
    have hx_eq : x = ((∑ j : Fin n, c j • unramifiedIntegralBasis K n j :
        𝒪[UnramifiedExtension K n]) : UnramifiedExtension K n) := by
      conv_lhs => rw [← (unramifiedCoordEquiv K n).symm_apply_apply x,
        unramifiedCoordEquiv_symm_apply]
      exact (coe_sum_smul_integralBasis K c).symm
    rw [hx_eq]
    exact SetLike.coe_mem _
  · lift x to 𝒪[UnramifiedExtension K n] using hx
    rw [unramifiedCoordEquiv_coe_integer]
    exact SetLike.coe_mem _

/-- The preimage of `TauCeti.integerBox K (Fin n)` under `unramifiedCoordEquiv K n` is the
valuation ring `𝒪[UnramifiedExtension K n]`. -/
theorem preimage_integerBox_unramifiedCoordEquiv (n : ℕ) [NeZero n] :
    unramifiedCoordEquiv K n ⁻¹' TauCeti.integerBox K (Fin n) =
      (𝒪[UnramifiedExtension K n] : Set (UnramifiedExtension K n)) := by
  ext x
  exact mem_integerBox_unramifiedCoordEquiv_iff x

/-- **Isometric norm identity for the unramified extension**: for every
`x : UnramifiedExtension K n`,
`\lvert x \rvert_L = (\max_{1 \le j \le n} \lvert (U x)_j \rvert_K)^n`. -/
theorem normalizedAbsoluteValue_unramified_eq_sup_pow {n : ℕ} [NeZero n]
    (x : UnramifiedExtension K n) :
    (TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) x : ℝ) =
      (supAbs (unramifiedCoordEquiv K n x)) ^ n := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, NNRat.cast_zero, map_zero, supAbs_eq_zero_iff.mpr rfl, zero_pow (NeZero.ne n)]
  set y : Fin n → K := unramifiedCoordEquiv K n x
  have hy_ne : y ≠ 0 := fun h0 ↦ hx ((unramifiedCoordEquiv K n).injective (by simpa [y] using h0))
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n ↦ (TauCeti.normalizedAbsoluteValue K (y j) : ℝ))
  rw [← supAbs_def] at hj_max
  have hy_max_pos : 0 < supAbs y :=
    lt_of_le_of_ne (supAbs_nonneg y) (Ne.symm (supAbs_eq_zero_iff.not.mpr hy_ne))
  have hyj_ne : y j_max ≠ 0 := fun h0 ↦ by
    rw [hj_max, h0, map_zero, NNRat.cast_zero] at hy_max_pos
    exact lt_irrefl 0 hy_max_pos
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let π : Kˣ := Units.mk0 (ϖ : K) fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hπ : TauCeti.normalizedValuation K π = .ofAdd 1 := TauCeti.normalizedValuation_irreducible hϖ
  set m : ℤ := (TauCeti.normalizedValuation K (Units.mk0 (y j_max) hyj_ne)).toAdd
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hyj_abs : (TauCeti.normalizedAbsoluteValue K (y j_max) : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ (-m) := by
    rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero (y j_max) hyj_ne]
    push_cast
    rfl
  let c : Kˣ := π ^ (-m)
  have hc_abs : (TauCeti.normalizedAbsoluteValue K (c : K) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ m := by
    rw [TauCeti.normalizedAbsoluteValue_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ, toAdd_ofAdd, neg_neg]
    push_cast
    rfl
  let x' : UnramifiedExtension K n := (c : K) • x
  have hx'_coord (j : Fin n) : unramifiedCoordEquiv K n x' j = (c : K) * y j := by
    simp [x', y, map_smul]
  have hx'_int : x' ∈ 𝒪[UnramifiedExtension K n] := by
    rw [← mem_integerBox_unramifiedCoordEquiv_iff, TauCeti.mem_integerBox]
    intro j
    rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
    have hle : (TauCeti.normalizedAbsoluteValue K (unramifiedCoordEquiv K n x' j) : ℝ) ≤ 1 := by
      rw [hx'_coord j, map_mul, NNRat.cast_mul, hc_abs]
      calc (Nat.card 𝓀[K] : ℝ) ^ m * (TauCeti.normalizedAbsoluteValue K (y j) : ℝ)
        _ ≤ (Nat.card 𝓀[K] : ℝ) ^ m * supAbs y :=
            mul_le_mul_of_nonneg_left (normalizedAbsoluteValue_le_supAbs y j) (by positivity)
        _ = (Nat.card 𝓀[K] : ℝ) ^ m * (Nat.card 𝓀[K] : ℝ) ^ (-m) := by rw [hj_max, hyj_abs]
        _ = 1 := by
            rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hq_pos,
              Int.cast_neg, add_neg_cancel, Real.rpow_zero]
    exact (NNRat.cast_le (K := ℝ)).mp (hle.trans_eq NNRat.cast_one.symm)
  let a' : 𝒪[UnramifiedExtension K n] := ⟨x', hx'_int⟩
  have ha'_unit : IsUnit a' := by
    rw [TauCeti.IsUnramified.isUnit_iff_exists_isUnit_repr (unramifiedIntegralBasis K n) a']
    refine ⟨j_max, ?_⟩
    rw [Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K)),
      ← TauCeti.normalizedAbsoluteValue_eq_one_iff]
    have h1 : (TauCeti.normalizedAbsoluteValue K
        (((unramifiedIntegralBasis K n).repr a' j_max : 𝒪[K]) : K) : ℝ) = 1 := by
      rw [← unramifiedCoordEquiv_coe_integer, hx'_coord j_max, map_mul, NNRat.cast_mul,
        hc_abs, hyj_abs, ← Real.rpow_intCast, ← Real.rpow_intCast,
        ← Real.rpow_add hq_pos, Int.cast_neg, add_neg_cancel, Real.rpow_zero]
    exact NNRat.cast_inj.mp (h1.trans NNRat.cast_one.symm)
  have hx'_abs : (TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) x' : ℝ) = 1 := by
    obtain ⟨u', hu'⟩ := ha'_unit
    have h1 : (a' : UnramifiedExtension K n) = ((u' : 𝒪[UnramifiedExtension K n]) : _) := by
      rw [hu']
    change (TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n)
      (a' : UnramifiedExtension K n) : ℝ) = 1
    rw [h1, TauCeti.normalizedAbsoluteValue_coe_unit, NNRat.cast_one]
  let cL : (UnramifiedExtension K n)ˣ :=
    Units.map (algebraMap K (UnramifiedExtension K n) : K →* UnramifiedExtension K n) c
  have hcL_val : TauCeti.normalizedValuation (UnramifiedExtension K n) cL = .ofAdd (-m) := by
    rw [TauCeti.IsUnramified.normalizedValuation_algebraMap,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ]
  have hcL_abs : (TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) (cL : _) : ℝ) =
      ((Nat.card 𝓀[K] : ℝ) ^ m) ^ n := by
    rw [TauCeti.normalizedAbsoluteValue_coe, hcL_val, toAdd_ofAdd, neg_neg,
      natCard_residueField_unramifiedExtension K n]
    push_cast
    rw [← zpow_natCast, ← zpow_mul, mul_comm (n : ℤ) m, zpow_mul, zpow_natCast]
  have hx'_mul : x' = (cL : UnramifiedExtension K n) * x := by
    simp [x', cL, Algebra.smul_def]
  rw [hx'_mul, map_mul, NNRat.cast_mul, hcL_abs] at hx'_abs
  have hpow_ne : ((Nat.card 𝓀[K] : ℝ) ^ m) ^ n ≠ 0 := pow_ne_zero n (zpow_ne_zero m hq_pos.ne')
  calc (TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) x : ℝ)
    _ = (((Nat.card 𝓀[K] : ℝ) ^ m) ^ n)⁻¹ *
          (((Nat.card 𝓀[K] : ℝ) ^ m) ^ n *
            (TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) x : ℝ)) := by
        rw [inv_mul_cancel_left₀ hpow_ne]
    _ = (((Nat.card 𝓀[K] : ℝ) ^ m) ^ n)⁻¹ * 1 := by rw [hx'_abs]
    _ = ((Nat.card 𝓀[K] : ℝ) ^ (-m)) ^ n := by
        rw [mul_one, ← inv_pow, ← Real.rpow_intCast, ← Real.rpow_neg hq_pos.le,
          ← Int.cast_neg, Real.rpow_intCast]
    _ = (supAbs y) ^ n := by rw [hj_max, hyj_abs]

/-- The `1 / n`-th power of the normalized absolute value on `UnramifiedExtension K n` equals
`supAbs (unramifiedCoordEquiv K n x)`. -/
theorem rpow_inv_natCast_normalizedAbsoluteValue_unramified {n : ℕ} [NeZero n]
    (x : UnramifiedExtension K n) :
    (TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) x : ℝ) ^ ((n : ℝ)⁻¹) =
      supAbs (unramifiedCoordEquiv K n x) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [normalizedAbsoluteValue_unramified_eq_sup_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (supAbs_nonneg _), mul_inv_cancel₀ hn, Real.rpow_one]

end BasisAndIsometry

section BallHaarAndOperator

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- `unramifiedCoordEquiv K n` is a homeomorphism `UnramifiedExtension K n ≃ₜ (Fin n → K)`. -/
noncomputable def unramifiedCoordHomeomorph (n : ℕ) [NeZero n] :
    UnramifiedExtension K n ≃ₜ (Fin n → K) where
  toEquiv := (unramifiedCoordEquiv K n).toEquiv
  continuous_toFun := by
    have htopK : TauCeti.normalizedNormedFieldTopology K = ‹TopologicalSpace K› :=
      TauCeti.normalizedNormedField_topology_eq K
    have htopL : TauCeti.algebraicExtensionNormedFieldTopology K (UnramifiedExtension K n) =
        instTopologicalSpaceUnramifiedExtension K n :=
      TauCeti.algebraicExtensionNormedFieldTopology_eq K (UnramifiedExtension K n)
    have hcont : @Continuous (UnramifiedExtension K n) (Fin n → K)
        (TauCeti.algebraicExtensionNormedFieldTopology K (UnramifiedExtension K n))
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
          (fun _ ↦ TauCeti.normalizedNormedFieldTopology K))
        (unramifiedCoordEquiv K n) := by
      let _ := TauCeti.normalizedNontriviallyNormedField K
      have _ := TauCeti.normalizedNormedField_completeSpace K
      have _ := TauCeti.normalizedNormedField_isUltrametricDist K
      let _ : NormedField (UnramifiedExtension K n) :=
        TauCeti.algebraicExtensionNormedField K (UnramifiedExtension K n)
      let _ : NormedSpace K (UnramifiedExtension K n) :=
        spectralNorm.normedSpace K (UnramifiedExtension K n)
      let _ : TopologicalSpace (UnramifiedExtension K n) :=
        TauCeti.algebraicExtensionNormedFieldTopology K (UnramifiedExtension K n)
      let _ : TopologicalSpace (Fin n → K) :=
        @Pi.topologicalSpace (Fin n) (fun _ ↦ K)
          (fun _ ↦ TauCeti.normalizedNormedFieldTopology K)
      exact LinearMap.continuous_of_finiteDimensional (unramifiedCoordEquiv K n).toLinearMap
    rwa [htopK, htopL] at hcont
  continuous_invFun := by
    have htopK : TauCeti.normalizedNormedFieldTopology K = ‹TopologicalSpace K› :=
      TauCeti.normalizedNormedField_topology_eq K
    have htopL : TauCeti.algebraicExtensionNormedFieldTopology K (UnramifiedExtension K n) =
        instTopologicalSpaceUnramifiedExtension K n :=
      TauCeti.algebraicExtensionNormedFieldTopology_eq K (UnramifiedExtension K n)
    have hcont : @Continuous (Fin n → K) (UnramifiedExtension K n)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
          (fun _ ↦ TauCeti.normalizedNormedFieldTopology K))
        (TauCeti.algebraicExtensionNormedFieldTopology K (UnramifiedExtension K n))
        (fun y : Fin n → K ↦ (unramifiedCoordEquiv K n).symm y) := by
      let _ := TauCeti.normalizedNontriviallyNormedField K
      have _ := TauCeti.normalizedNormedField_completeSpace K
      have _ := TauCeti.normalizedNormedField_isUltrametricDist K
      let _ : NormedField (UnramifiedExtension K n) :=
        TauCeti.algebraicExtensionNormedField K (UnramifiedExtension K n)
      let _ : NormedSpace K (UnramifiedExtension K n) :=
        spectralNorm.normedSpace K (UnramifiedExtension K n)
      let _ : TopologicalSpace (UnramifiedExtension K n) :=
        TauCeti.algebraicExtensionNormedFieldTopology K (UnramifiedExtension K n)
      simp_rw [unramifiedCoordEquiv_symm_apply]
      let _ : TopologicalSpace K := TauCeti.normalizedNormedFieldTopology K
      let _ : TopologicalSpace (Fin n → K) := Pi.topologicalSpace
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_apply a).smul continuous_const).add ih
    rwa [htopK, htopL] at hcont

/-- An element `x : UnramifiedExtension K n` lies in
`TauCeti.valuationBall (UnramifiedExtension K n) (-N)` if and only if
`supAbs (unramifiedCoordEquiv K n x) ≤ q ^ N`. -/
theorem mem_valuationBall_unramified_iff_supAbs_le {n : ℕ} [NeZero n] (N : ℤ)
    (x : UnramifiedExtension K n) :
    x ∈ TauCeti.valuationBall (UnramifiedExtension K n) (-N) ↔
      supAbs (unramifiedCoordEquiv K n x) ≤ (Nat.card 𝓀[K] : ℝ) ^ N := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg,
    ← NNRat.cast_le (K := ℝ), NNRat.cast_zpow, NNRat.cast_natCast,
    normalizedAbsoluteValue_unramified_eq_sup_pow,
    natCard_residueField_unramifiedExtension K n, Nat.cast_pow]
  simp_rw [← zpow_natCast, ← zpow_mul, mul_comm (n : ℤ) N, zpow_mul, zpow_natCast]
  exact pow_le_pow_iff_left₀ (supAbs_nonneg _) (by positivity) (NeZero.ne n)

variable (K) in
/-- The preimage of `TauCeti.localLatticeBox K n (-N)` under `unramifiedCoordEquiv K n` is
`TauCeti.valuationBall (UnramifiedExtension K n) (-N)`. -/
theorem preimage_localLatticeBox_unramifiedCoordEquiv (n : ℕ) [NeZero n] (N : ℤ) :
    unramifiedCoordEquiv K n ⁻¹' (TauCeti.localLatticeBox K n (-N) : Set (Fin n → K)) =
      TauCeti.valuationBall (UnramifiedExtension K n) (-N) := by
  ext x
  rw [Set.mem_preimage, SetLike.mem_coe, mem_localLatticeBox_iff_supAbs_le, neg_neg,
    mem_valuationBall_unramified_iff_supAbs_le]

variable (K) in
/-- `unramifiedCoordEquiv K n` maps `TauCeti.valuationBall (UnramifiedExtension K n) (-N)`
bijectively onto `{y : Fin n → K | supAbs y ≤ (Nat.card 𝓀[K] : ℝ) ^ N}`. -/
theorem bijOn_unramifiedCoordEquiv_valuationBall (n : ℕ) [NeZero n] (N : ℤ) :
    Set.BijOn (unramifiedCoordEquiv K n)
      (TauCeti.valuationBall (UnramifiedExtension K n) (-N))
      {y : Fin n → K | supAbs y ≤ (Nat.card 𝓀[K] : ℝ) ^ N} := by
  refine ⟨fun x hx ↦ (mem_valuationBall_unramified_iff_supAbs_le N x).mp hx,
    (unramifiedCoordEquiv K n).injective.injOn, fun y hy ↦ ?_⟩
  refine ⟨(unramifiedCoordEquiv K n).symm y, ?_, LinearEquiv.apply_symm_apply _ y⟩
  rw [mem_valuationBall_unramified_iff_supAbs_le, LinearEquiv.apply_symm_apply]
  exact hy

variable (K) in
/-- **Haar measure preservation**: pushing forward the normalized additive Haar measure on
`UnramifiedExtension K n` along `unramifiedCoordEquiv K n` yields the `n`-fold product Haar
measure on `Fin n → K`. -/
theorem map_unramifiedCoordEquiv_localAddHaar [MeasurableSpace K] [BorelSpace K]
    (n : ℕ) [NeZero n] :
    Measure.map (unramifiedCoordEquiv K n)
        (TauCeti.localAddHaar (UnramifiedExtension K n)) =
      Measure.pi (fun _ : Fin n ↦ TauCeti.localAddHaar K) := by
  let B : TopologicalSpace.PositiveCompacts (Fin n → K) :=
    ⟨⟨TauCeti.integerBox K (Fin n), TauCeti.isCompact_integerBox⟩, by
      rw [TauCeti.isOpen_integerBox.interior_eq]
      exact ⟨0, TauCeti.mem_integerBox.mpr fun _ ↦ zero_mem _⟩⟩
  let e : UnramifiedExtension K n ≃ᵐ (Fin n → K) :=
    (unramifiedCoordHomeomorph K n).toMeasurableEquiv
  let μ₁ : Measure (Fin n → K) :=
    Measure.map (unramifiedCoordEquiv K n) (TauCeti.localAddHaar (UnramifiedExtension K n))
  let μ₂ : Measure (Fin n → K) := Measure.pi (fun _ : Fin n ↦ TauCeti.localAddHaar K)
  have hμ₁_eq : μ₁ = Measure.map e (TauCeti.localAddHaar (UnramifiedExtension K n)) := rfl
  have hσ₁ : SigmaFinite μ₁ := by
    rw [hμ₁_eq]
    exact e.sigmaFinite_map
  have hinv₁ : IsAddLeftInvariant μ₁ := ⟨fun c ↦ by
    rw [hμ₁_eq, Measure.map_map (measurable_const_add c) e.measurable]
    have hcomp : ((fun x ↦ c + x) ∘ e) =
        (e ∘ fun z ↦ (unramifiedCoordEquiv K n).symm c + z) := by
      refine funext fun z ↦ ?_
      change c + unramifiedCoordEquiv K n z =
        unramifiedCoordEquiv K n ((unramifiedCoordEquiv K n).symm c + z)
      rw [map_add, LinearEquiv.apply_symm_apply]
    rw [hcomp, ← Measure.map_map e.measurable (measurable_const_add _), map_add_left_eq_self]⟩
  have hB₁ : μ₁ B = 1 := by
    rw [hμ₁_eq, e.map_apply]
    change TauCeti.localAddHaar (UnramifiedExtension K n)
      (unramifiedCoordEquiv K n ⁻¹' TauCeti.integerBox K (Fin n)) = 1
    rw [preimage_integerBox_unramifiedCoordEquiv, TauCeti.localAddHaar_integer]
  have hB₂ : μ₂ B = 1 := by
    change Measure.pi (fun _ : Fin n ↦ TauCeti.localAddHaar K) (TauCeti.integerBox K (Fin n)) = 1
    rw [TauCeti.integerBox_def, Measure.pi_pi]
    simp [TauCeti.localAddHaar_integer]
  exact ((Measure.addHaarMeasure_eq_iff B μ₁).mpr hB₁).symm.trans
    ((Measure.addHaarMeasure_eq_iff B μ₂).mpr hB₂)

/-- **Operator equivalence between $D^{\alpha, n}$ on $K^n$ and $D_L^{\alpha/n}$ on $L$**:
under the coordinate isomorphism `U = unramifiedCoordEquiv K n : L ≃ₗ[K] (Fin n → K)`, the
$n$-dimensional Vladimirov--Taibleson fractional differential operator of order $\alpha > 0$ on
$K^n$ coincides with the one-dimensional Vladimirov--Taibleson operator of order
$\gamma = \alpha / n$ on $L = \mathrm{UnramifiedExtension}\ K\ n$. -/
theorem unramified_vt_operator_eq {n : ℕ} [NeZero n] [MeasurableSpace K] [BorelSpace K]
    {α : ℝ} (hα : 0 < α) (N : ℤ) (x : UnramifiedExtension K n) (u : (Fin n → K) → ℂ) :
    ((Nat.card 𝓀[K] : ℂ) ^ (α : ℂ) - 1) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(α : ℂ) - (n : ℂ))) *
      ∫ y : Fin n → K,
        ((TauCeti.localLatticeBox K n (-N) : Set (Fin n → K)).indicator u
            (unramifiedCoordEquiv K n x) -
          (TauCeti.localLatticeBox K n (-N) : Set (Fin n → K)).indicator u y) /
          ((supAbs (unramifiedCoordEquiv K n x - y) : ℂ) ^ ((n : ℂ) + (α : ℂ)))
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar K) =
    (1 - (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * ((α / (n : ℝ) : ℝ) : ℂ))) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(n : ℂ) * (((α / (n : ℝ) : ℝ) : ℂ) + 1))) *
      ∫ z : UnramifiedExtension K n,
        ((TauCeti.valuationBall (UnramifiedExtension K n) (-N)).indicator
            (u ∘ unramifiedCoordEquiv K n) z -
          (TauCeti.valuationBall (UnramifiedExtension K n) (-N)).indicator
            (u ∘ unramifiedCoordEquiv K n) x) /
          ((TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) (z - x) : ℝ) : ℂ) ^
            (((α / (n : ℝ) : ℝ) : ℂ) + 1)
        ∂(TauCeti.localAddHaar (UnramifiedExtension K n)) := by
  let U := unramifiedCoordEquiv K n
  let e : UnramifiedExtension K n ≃ᵐ (Fin n → K) :=
    (unramifiedCoordHomeomorph K n).toMeasurableEquiv
  have he_coe : (e : UnramifiedExtension K n → (Fin n → K)) = U := rfl
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_real_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hγ_mul : (n : ℂ) * ((α / (n : ℝ) : ℝ) : ℂ) = (α : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel₀ _ hn_ne]
  have hγ_exp : -(n : ℂ) * (((α / (n : ℝ) : ℝ) : ℂ) + 1) = -(α : ℂ) - (n : ℂ) := by
    linear_combination -hγ_mul
  rw [← map_unramifiedCoordEquiv_localAddHaar K n, ← he_coe, e.measurableEmbedding.integral_map]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [he_coe]
  change ((Nat.card 𝓀[K] : ℂ) ^ (α : ℂ) - 1) /
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(α : ℂ) - (n : ℂ))) *
      (((TauCeti.localLatticeBox K n (-N) : Set (Fin n → K)).indicator u (U x) -
        (TauCeti.localLatticeBox K n (-N) : Set (Fin n → K)).indicator u (U z)) /
        ((supAbs (U x - U z) : ℂ) ^ ((n : ℂ) + (α : ℂ)))) =
    (1 - (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * ((α / (n : ℝ) : ℝ) : ℂ))) /
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(n : ℂ) * (((α / (n : ℝ) : ℝ) : ℂ) + 1))) *
      (((TauCeti.valuationBall (UnramifiedExtension K n) (-N)).indicator (u ∘ U) z -
        (TauCeti.valuationBall (UnramifiedExtension K n) (-N)).indicator (u ∘ U) x) /
        ((TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) (z - x) : ℝ) : ℂ) ^
          (((α / (n : ℝ) : ℝ) : ℂ) + 1))
  have hind_eq (w : UnramifiedExtension K n) :
      (TauCeti.valuationBall (UnramifiedExtension K n) (-N)).indicator (u ∘ U) w =
        (TauCeti.localLatticeBox K n (-N) : Set (Fin n → K)).indicator u (U w) := by
    rw [← preimage_localLatticeBox_unramifiedCoordEquiv K n N]
    rfl
  have hdenom :
      ((supAbs (U x - U z) : ℂ) ^ ((n : ℂ) + (α : ℂ))) =
        ((TauCeti.normalizedAbsoluteValue (UnramifiedExtension K n) (z - x) : ℝ) : ℂ) ^
          (((α / (n : ℝ) : ℝ) : ℂ) + 1) := by
    have hsup_eq : supAbs (U x - U z) = supAbs (U (z - x)) := by
      rw [← map_sub, ← supAbs_neg, ← map_neg, neg_sub]
    rw [hsup_eq, normalizedAbsoluteValue_unramified_eq_sup_pow (z - x)]
    set r : ℝ := supAbs (U (z - x))
    have hr0 : 0 ≤ r := supAbs_nonneg _
    rcases eq_or_lt_of_le hr0 with hr | hr
    · rw [← hr, zero_pow (NeZero.ne n), Complex.ofReal_zero]
      have hexp1 : (n : ℂ) + (α : ℂ) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.zero_re] at hre
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
        linarith
      have hexp2 : ((α / (n : ℝ) : ℝ) : ℂ) + 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
        have : 0 < α / (n : ℝ) := div_pos hα hn_pos
        linarith
      rw [Complex.zero_cpow hexp1, Complex.zero_cpow hexp2]
    · have hrn_pos : 0 < r ^ n := pow_pos hr n
      have h1 : (r : ℂ) ^ ((n : ℂ) + (α : ℂ)) = ((r ^ ((n : ℝ) + α) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_cpow hr0]
      have h2 : ((r ^ n : ℝ) : ℂ) ^ (((α / (n : ℝ) : ℝ) : ℂ) + 1) =
          (((r ^ n) ^ (α / (n : ℝ) + 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow hrn_pos.le]
      rw [h1, h2]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
      congr 1
      field_simp [hn_real_ne]
      ring
  rw [hind_eq z, hind_eq x, hdenom, hγ_mul, hγ_exp]
  ring

end BallHaarAndOperator

end Papers.arxiv_2606_20567
