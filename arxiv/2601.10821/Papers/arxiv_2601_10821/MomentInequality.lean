module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.C3Bounds
public import Papers.arxiv_2601_10821.DualizingModule
public import Papers.arxiv_2601_10821.ModulePresentation

import Mathlib.Algebra.CharP.LocalRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Fundamental Moment Inequality and Independent Entry Perturbations

Formalizes cokernel surjection moments and large-deviation sums, independent-entry random matrices
and matrix convolution, spanning-tuple and affine `(0, 1)` reductions, the uniform Fourier gap in
`minNonzeroModProb`, quantitative and qualitative fundamental moment inequalities, stability under
independent additive perturbations and uniform entry replacements, and $R^\times$-orbit bounds on
dualizing submodules $\omega_I$ under standard Lean axioms.

## Main declarations
- `probMatrixKer`, `cokerSurjMoment`, `surjLargeDevSum`, `spanningLinCombLargeDevSum`,
  `surjLinearMapEquivSpanningTuple`
- `indepVecPMF`, `indepEntryMatrixPMF`, `pmfMatrixAdd`, `pmfMatrixAdd_eq_addConv`,
  `mixedEntryMatrixPMF`, `notIdealCosetSupported_uniformOfFinite`,
  `notAffineSubringSupported_uniformOfFinite`
- `exists_fourier_gap_nat_of_minNonzeroModProb`, `spanningLinCombLargeDevSum_le`,
  `surjLargeDevSum_iidMatrixPMF_le_of_minNonzeroModProb`, `surjLargeDevSum_iidMatrixPMF_le`,
  `exists_theta_lt_one_surjLargeDevSum_le`, `surjLargeDevSum_pmfMatrixAdd_le`,
  `surjLargeDevSum_mixedEntryMatrixPMF_le`, `orbitLargeDevSum_iidMatrixPMF_le`,
  `orbitLargeDevSum_mixedEntryMatrixPMF_le`

## Source correspondence
Corresponds to `Main_File.tex` (§2.3, lines 1215–1242; §3.1,
lines 1290–1520; §3.5.2, lines 2484–2489; §3.6, lines 2493–2555):
`\label{eqn:momentdefinition}`, and
`\label{eqn:linfsumbound}`.

## Formalization notes

See `Papers/arxiv_2601_10821/README.md` for affine invariance of `NotAffineSubringSupported`
vs. `NotSubringCosetSupported` (lines 1503–1505).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2601_10821

/-! ### 1. Matrix-kernel events, cokernel surjection moments, and spanning-tuple reduction -/

section MatrixKerAndMoments

/-- `matrixColSpan A ≤ K` iff every column of `A` lies in `K`. -/
@[simp, grind =]
theorem matrixColSpan_le_iff {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) R) (K : Submodule R (Fin n → R)) :
    matrixColSpan A ≤ K ↔ ∀ j : Fin k, A.col j ∈ K := by
  rw [matrixColSpan_eq_span_col, Submodule.span_le, Set.range_subset_iff]; rfl

/-- The column span of `A` lies in `LinearMap.ker f` iff `f` vanishes on every column of `A`. -/
@[grind =]
theorem matrixColSpan_le_ker_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (f : (Fin n → R) →ₗ[R] M) :
    matrixColSpan A ≤ LinearMap.ker f ↔ ∀ j : Fin k, f (A.col j) = 0 :=
  matrixColSpan_le_iff A (LinearMap.ker f)

/-- `f ∘ₗ A.mulVecLin = 0` iff `f` vanishes on every column of `A`. -/
theorem comp_mulVecLin_eq_zero_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (f : (Fin n → R) →ₗ[R] M) :
    f ∘ₗ A.mulVecLin = 0 ↔ ∀ j : Fin k, f (A.col j) = 0 := by
  rw [← LinearMap.range_le_ker_iff, ← matrixColSpan_def, matrixColSpan_le_ker_iff]

section ImplicitModule
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {n k : ℕ}

/-- Probability under `P` that `f : (Fin n → R) →ₗ[R] M` vanishes on every column of the matrix. -/
noncomputable def probMatrixKer (P : PMF (Matrix (Fin n) (Fin k) R))
    (f : (Fin n → R) →ₗ[R] M) : ℝ :=
  ∑' A : {A : Matrix (Fin n) (Fin k) R // ∀ j : Fin k, f (A.col j) = 0}, P.toProbDist A.1

lemma probMatrixKer_def (P : PMF (Matrix (Fin n) (Fin k) R)) (f : (Fin n → R) →ₗ[R] M) :
    probMatrixKer P f =
      ∑' A : {A : Matrix (Fin n) (Fin k) R // ∀ j : Fin k, f (A.col j) = 0}, P.toProbDist A.1 := rfl

/-- `probMatrixKer P f` as the pushforward probability of `True` under the column-zero event. -/
theorem probMatrixKer_eq_toProbDist_map (P : PMF (Matrix (Fin n) (Fin k) R))
    (f : (Fin n → R) →ₗ[R] M) : probMatrixKer P f =
      (P.map fun A : Matrix (Fin n) (Fin k) R ↦ ∀ j : Fin k, f (A.col j) = 0).toProbDist True := by
  rw [toProbDist_map, signedPushforward_apply, probMatrixKer_def]
  exact (Equiv.subtypeEquivRight fun _ ↦ ⟨eq_true, of_eq_true⟩).tsum_eq fun A ↦ P.toProbDist A.1

private lemma probMatrixKer_eq_toProbDist_map_cols (P : PMF (Matrix (Fin n) (Fin k) R))
    (f : (Fin n → R) →ₗ[R] M) : probMatrixKer P f =
      (P.map fun (A : Matrix (Fin n) (Fin k) R) (j : Fin k) ↦ f (A.col j)).toProbDist 0 := by
  rw [toProbDist_map, signedPushforward_apply, probMatrixKer_def]
  exact (Equiv.subtypeEquivRight fun _ ↦ funext_iff.symm).tsum_eq fun A ↦ P.toProbDist A.1

/-- `probMatrixKer P f` as an unrestricted series with an `if`-indicator. -/
theorem probMatrixKer_eq_tsum_ite (P : PMF (Matrix (Fin n) (Fin k) R)) (f : (Fin n → R) →ₗ[R] M)
    [DecidablePred fun A : Matrix (Fin n) (Fin k) R ↦ ∀ j : Fin k, f (A.col j) = 0] :
    probMatrixKer P f = ∑' A : Matrix (Fin n) (Fin k) R,
      if ∀ j : Fin k, f (A.col j) = 0 then P.toProbDist A else 0 :=
  (tsum_subtype {A : Matrix (Fin n) (Fin k) R | ∀ j, f (A.col j) = 0} P.toProbDist).trans
    (tsum_congr fun A ↦ by simp [Set.indicator_apply])

/-- Over a finite ring, `probMatrixKer P f` equals the finite sum over column-vanishing matrices. -/
theorem probMatrixKer_eq_sum_ite [Fintype R] (P : PMF (Matrix (Fin n) (Fin k) R))
    (f : (Fin n → R) →ₗ[R] M)
    [DecidablePred fun A : Matrix (Fin n) (Fin k) R ↦ ∀ j : Fin k, f (A.col j) = 0] :
    probMatrixKer P f = ∑ A : Matrix (Fin n) (Fin k) R,
      if ∀ j : Fin k, f (A.col j) = 0 then P.toProbDist A else 0 := by
  rw [probMatrixKer_eq_tsum_ite, tsum_fintype]

lemma probMatrixKer_nonneg (P : PMF (Matrix (Fin n) (Fin k) R)) (f : (Fin n → R) →ₗ[R] M) :
    0 ≤ probMatrixKer P f := probMatrixKer_eq_toProbDist_map P f ▸ PMF.toProbDist_nonneg _ _

lemma probMatrixKer_le_one (P : PMF (Matrix (Fin n) (Fin k) R)) (f : (Fin n → R) →ₗ[R] M) :
    probMatrixKer P f ≤ 1 := by
  rw [probMatrixKer_eq_toProbDist_map, PMF.toProbDist_apply, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)

private lemma probMatrixKer_comp_of_injective {N : Type*} [AddCommMonoid N] [Module R N]
    (P : PMF (Matrix (Fin n) (Fin k) R)) (f : (Fin n → R) →ₗ[R] M) {ι : M →ₗ[R] N}
    (hι : Function.Injective ι) : probMatrixKer P (ι ∘ₗ f) = probMatrixKer P f :=
  (Equiv.subtypeEquivRight fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ hι (h.trans (map_zero ι).symm), fun h ↦ by simp [h]⟩).tsum_eq fun A ↦ P.toProbDist A.1

private lemma linearMap_pi_apply_eq_sum_smul (f : (Fin n → R) →ₗ[R] M) (v : Fin n → R) :
    f v = ∑ i : Fin n, v i • f (Pi.single i 1) := by
  classical
  conv_lhs => rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : R) by ext j; simp [Pi.single_apply]]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul f (v i) _

/-- Evaluating `f` on column `j` of `A` gives `∑ i, A i j • f (Pi.single i 1)`. -/
theorem linearMap_col_eq_sum_smul (f : (Fin n → R) →ₗ[R] M) (A : Matrix (Fin n) (Fin k) R)
    (j : Fin k) : f (A.col j) = ∑ i : Fin n, A i j • f (Pi.single i 1) :=
  linearMap_pi_apply_eq_sum_smul f (A.col j)
end ImplicitModule

/-- Large-deviation truncated surjection moment over surjective maps `f : (Fin n → R) →ₗ[R] M`. -/
noncomputable def surjLargeDevSum {R : Type*} [Semiring R] {n k : ℕ}
    (P : PMF (Matrix (Fin n) (Fin k) R)) (M : Type*) [AddCommMonoid M] [Module R M] (ε₀ : ℝ) : ℝ :=
  ∑' f : {f : (Fin n → R) →ₗ[R] M // Function.Surjective f},
    max (probMatrixKer P f.1 - ((1 + ε₀) / (Nat.card M : ℝ)) ^ k) 0

lemma surjLargeDevSum_def {R : Type*} [Semiring R] {n k : ℕ} (P : PMF (Matrix (Fin n) (Fin k) R))
    (M : Type*) [AddCommMonoid M] [Module R M] (ε₀ : ℝ) : surjLargeDevSum P M ε₀ =
      ∑' f : {f : (Fin n → R) →ₗ[R] M // Function.Surjective f},
        max (probMatrixKer P f.1 - ((1 + ε₀) / (Nat.card M : ℝ)) ^ k) 0 := rfl

lemma surjLargeDevSum_nonneg {R : Type*} [Semiring R] {n k : ℕ} (P : PMF (Matrix (Fin n) (Fin k) R))
    (M : Type*) [AddCommMonoid M] [Module R M] (ε₀ : ℝ) : 0 ≤ surjLargeDevSum P M ε₀ :=
  tsum_nonneg fun _ ↦ le_max_right _ _

/-- Large-deviation sum over spanning $n$-tuples `m : Fin n → M` via `pmfLinfNorm`. -/
noncomputable def spanningLinCombLargeDevSum (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] (μ : PMF R) (ε₀ : ℝ) (n k : ℕ) : ℝ :=
  ∑' m : {m : Fin n → M // Submodule.span R (Set.range m) = ⊤},
    max (pmfLinfNorm (pmfLinComb m.1 μ) ^ k - ((1 + ε₀) / (Nat.card M : ℝ)) ^ k) 0

lemma spanningLinCombLargeDevSum_def (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    (μ : PMF R) (ε₀ : ℝ) (n k : ℕ) : spanningLinCombLargeDevSum R M μ ε₀ n k =
      ∑' m : {m : Fin n → M // Submodule.span R (Set.range m) = ⊤},
        max (pmfLinfNorm (pmfLinComb m.1 μ) ^ k - ((1 + ε₀) / (Nat.card M : ℝ)) ^ k) 0 := rfl

lemma spanningLinCombLargeDevSum_nonneg (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    (μ : PMF R) (ε₀ : ℝ) (n k : ℕ) : 0 ≤ spanningLinCombLargeDevSum R M μ ε₀ n k :=
  tsum_nonneg fun _ ↦ le_max_right _ _

/-- Bijection between surjective maps `(Fin n → R) →ₗ[R] M` and spanning $n$-tuples `Fin n → M`. -/
def surjLinearMapEquivSpanningTuple (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    (n : ℕ) : {f : (Fin n → R) →ₗ[R] M // Function.Surjective f} ≃
      {m : Fin n → M // Submodule.span R (Set.range m) = ⊤} where
  toFun f := ⟨fun i ↦ f.1 (Pi.single i 1), eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨v, rfl⟩ := f.2 y; rw [linearMap_pi_apply_eq_sum_smul]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  invFun := fun ⟨m, hm⟩ ↦ ⟨Fintype.linearCombination R m, LinearMap.range_eq_top.mp <|
    eq_top_iff.mpr <| by
      classical rw [← hm, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [Fintype.linearCombination_apply]⟩⟩
  left_inv f := Subtype.ext <| LinearMap.ext fun v ↦ by
    simpa [Fintype.linearCombination_apply] using (linearMap_pi_apply_eq_sum_smul f.1 v).symm
  right_inv _ := Subtype.ext <| funext fun _ ↦ by classical simp [Fintype.linearCombination_apply]

@[simp, grind =]
lemma surjLinearMapEquivSpanningTuple_apply {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (f : {f : (Fin n → R) →ₗ[R] M // Function.Surjective f}) (i : Fin n) :
    (surjLinearMapEquivSpanningTuple R M n f).1 i = f.1 (Pi.single i 1) := rfl

@[simp, grind =]
lemma surjLinearMapEquivSpanningTuple_symm_apply {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (m : {m : Fin n → M // Submodule.span R (Set.range m) = ⊤})
    (v : Fin n → R) :
    ((surjLinearMapEquivSpanningTuple R M n).symm m).1 v = ∑ i : Fin n, v i • m.1 i := by
  simp [surjLinearMapEquivSpanningTuple, Fintype.linearCombination_apply]

/-- Expected number of surjective $R$-linear maps `matrixCoker A →ₗ[R] M` for `A ~ P`. -/
noncomputable def cokerSurjMoment {R : Type*} [CommRing R] {n k : ℕ}
    (P : PMF (Matrix (Fin n) (Fin k) R)) (M : Type*) [AddCommGroup M] [Module R M] : ℝ :=
  ∑' A : Matrix (Fin n) (Fin k) R,
    P.toProbDist A * (Nat.card {g : matrixCoker A →ₗ[R] M // Function.Surjective g} : ℝ)

lemma cokerSurjMoment_def {R : Type*} [CommRing R] {n k : ℕ} (P : PMF (Matrix (Fin n) (Fin k) R))
    (M : Type*) [AddCommGroup M] [Module R M] :
    cokerSurjMoment P M = ∑' A : Matrix (Fin n) (Fin k) R,
      P.toProbDist A * (Nat.card {g : matrixCoker A →ₗ[R] M // Function.Surjective g} : ℝ) := rfl

private def cokerSurjEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) R) : {g : matrixCoker A →ₗ[R] M // Function.Surjective g} ≃
      {f : {f : (Fin n → R) →ₗ[R] M // Function.Surjective f} //
        ∀ j : Fin k, f.1 (A.col j) = 0} where
  toFun g := ⟨⟨g.1 ∘ₗ (matrixColSpan A).mkQ, g.2.comp (Submodule.mkQ_surjective _)⟩, fun j ↦ by
    have hmem : A.col j ∈ matrixColSpan A :=
      matrixColSpan_eq_span_col A ▸ Submodule.subset_span ⟨j, rfl⟩
    simp [(Submodule.Quotient.mk_eq_zero _).mpr hmem]⟩
  invFun f := ⟨(matrixColSpan A).liftQ f.1.1 ((matrixColSpan_le_ker_iff A f.1.1).mpr f.2),
    fun y ↦ let ⟨v, hv⟩ := f.1.2 y; ⟨(matrixColSpan A).mkQ v, by rw [← hv]; rfl⟩⟩
  left_inv g := Subtype.ext <| LinearMap.ext fun q ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  right_inv _ := Subtype.ext <| Subtype.ext <| LinearMap.ext fun _ ↦ rfl

/-- Over finite `R` and `M`, `cokerSurjMoment P M` equals `∑' f, probMatrixKer P f.1`. -/
theorem cokerSurjMoment_eq_sum_probMatrixKer {R M : Type*} [CommRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] {n k : ℕ} (P : PMF (Matrix (Fin n) (Fin k) R)) :
    cokerSurjMoment P M =
      ∑' f : {f : (Fin n → R) →ₗ[R] M // Function.Surjective f}, probMatrixKer P f.1 := by
  classical
  cases nonempty_fintype R; cases nonempty_fintype M
  have _ : Finite ((Fin n → R) →ₗ[R] M) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  cases nonempty_fintype ((Fin n → R) →ₗ[R] M); rw [cokerSurjMoment_def, tsum_fintype, tsum_fintype]
  have hcard (A : Matrix (Fin n) (Fin k) R) :
      (Nat.card {g : matrixCoker A →ₗ[R] M // Function.Surjective g} : ℝ) =
        ∑ f : {f : (Fin n → R) →ₗ[R] M // Function.Surjective f},
          if ∀ j : Fin k, f.1 (A.col j) = 0 then (1 : ℝ) else 0 := by
    rw [Nat.card_congr (cokerSurjEquiv A), Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_boole]
  simp_rw [hcard, Finset.mul_sum, mul_ite, mul_one, mul_zero]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ (probMatrixKer_eq_sum_ite P f.1).symm

/-- Rewritten cokernel surjection moment in pushforward probability form. -/
theorem cokerSurjMoment_eq_sum_toProbDist_map {R M : Type*} [CommRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] {n k : ℕ} (P : PMF (Matrix (Fin n) (Fin k) R)) :
    cokerSurjMoment P M = ∑' f : {f : (Fin n → R) →ₗ[R] M // Function.Surjective f},
      (P.map (fun A ↦ ∀ j : Fin k, f.1 (A.col j) = 0)).toProbDist True :=
  (cokerSurjMoment_eq_sum_probMatrixKer P).trans <|
    tsum_congr fun f ↦ probMatrixKer_eq_toProbDist_map P f.1

end MatrixKerAndMoments

/-! ### 2. General independent-entry random matrices, matrix convolution, and uniform replacement -/

section IndepEntryAndMatrixConv

/-- Independent product probability mass function on `Fin n → R` with marginals `ν`. -/
noncomputable def indepVecPMF {R : Type*} : {n : ℕ} → (Fin n → PMF R) → PMF (Fin n → R)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, ν => (ν 0).bind fun r ↦ (indepVecPMF (Fin.tail ν)).map fun v ↦ Fin.cons r v

@[simp, grind =]
lemma indepVecPMF_apply {R : Type*} {n : ℕ} (ν : Fin n → PMF R) (v : Fin n → R) :
    indepVecPMF ν v = ∏ i : Fin n, ν i (v i) := by
  classical
  induction n with
  | zero => obtain rfl : v = Fin.elim0 := Subsingleton.elim v Fin.elim0; simp [indepVecPMF]
  | succ n ih =>
      rw [indepVecPMF, PMF.bind_apply, Fin.prod_univ_succ]
      have hconst (r : R) : ((indepVecPMF (Fin.tail ν)).map (Fin.cons r)) v =
          if r = v 0 then indepVecPMF (Fin.tail ν) (Fin.tail v) else 0 := by
        rw [PMF.map_apply]; by_cases hr : r = v 0
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hr).elim, tsum_eq_single (Fin.tail v)]
          · simp [hr]
          · intro w hw
            simp [show v ≠ Fin.cons r w from
              fun h ↦ hw (by simpa using (congr_arg Fin.tail h).symm)]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hr h).elim, tsum_eq_zero_iff.mpr]
          intro w
          simp [show v ≠ Fin.cons r w from fun h ↦ hr (by simpa using (congr_fun h 0).symm)]
      simp_rw [hconst, mul_ite, mul_zero, tsum_ite_eq, ih, Fin.tail_def]

lemma indepVecPMF_const {R : Type*} (n : ℕ) (μ : PMF R) :
    indepVecPMF (fun _ : Fin n ↦ μ) = iidVecPMF n μ := by
  ext v; rw [indepVecPMF_apply, iidVecPMF_apply]

private lemma indepVecPMF_map_coord {X Y : Type*} {n : ℕ} (ν : Fin n → PMF X) (g : Fin n → X → Y) :
    (indepVecPMF ν).map (fun v i ↦ g i (v i)) = indepVecPMF (fun i ↦ (ν i).map (g i)) := by
  induction n with
  | zero => simp [indepVecPMF, PMF.pure_map, Subsingleton.elim (fun _ : Fin 0 ↦ _) Fin.elim0]
  | succ n ih =>
      rw [indepVecPMF, indepVecPMF, PMF.map_bind, PMF.bind_map]
      refine congr_arg _ (funext fun r ↦ ?_); dsimp only [Function.comp_def]
      rw [show Fin.tail (fun i ↦ (ν i).map (g i)) = fun i ↦ (Fin.tail ν i).map (Fin.tail g i)
        from rfl, ← ih (Fin.tail ν) (Fin.tail g), PMF.map_comp, PMF.map_comp]
      exact congr_arg (fun f ↦ PMF.map f _)
        (funext fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)

private lemma addConv_eq_bind {G : Type*} [Add G] (p q : PMF G) :
    p.addConv q = p.bind fun x ↦ q.map (x + ·) := by
  classical
  ext z
  rw [PMF.addConv_def, PMF.map_apply, _root_.tsum_prod', PMF.bind_apply]
  refine tsum_congr fun x ↦ ?_
  rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ by rw [PMF.prod_apply]; split_ifs <;> simp

private lemma addConv_indepVecPMF {G : Type*} [AddCommMonoid G] {n : ℕ} (ν₁ ν₂ : Fin n → PMF G) :
    (indepVecPMF ν₁).addConv (indepVecPMF ν₂) =
      indepVecPMF fun i ↦ (ν₁ i).addConv (ν₂ i) := by
  induction n with
  | zero =>
      rw [indepVecPMF, indepVecPMF, indepVecPMF, PMF.addConv_pure_right, PMF.pure_map]
      exact congr_arg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
      rw [indepVecPMF, indepVecPMF, indepVecPMF,
        show Fin.tail (fun i ↦ (ν₁ i).addConv (ν₂ i)) =
          fun i ↦ (Fin.tail ν₁ i).addConv (Fin.tail ν₂ i) from rfl, ← ih]
      simp only [addConv_eq_bind, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine congr_arg _ (funext fun r₁ ↦ ?_); rw [PMF.bind_comm]
      exact congr_arg _ (funext fun r₂ ↦ congr_arg _ (funext fun v₁ ↦ congr_arg _
        (funext fun v₂ ↦ congr_arg PMF.pure (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i))))

/-- Random matrix distribution on `Matrix (Fin n) (Fin k) R` with independent entries `Ξ i j`. -/
noncomputable def indepEntryMatrixPMF {R : Type*} {n k : ℕ}
    (Ξ : Fin n → Fin k → PMF R) : PMF (Matrix (Fin n) (Fin k) R) :=
  (indepVecPMF fun i : Fin n ↦ indepVecPMF fun j : Fin k ↦ Ξ i j).map Matrix.of

lemma indepEntryMatrixPMF_def {R : Type*} {n k : ℕ} (Ξ : Fin n → Fin k → PMF R) :
    indepEntryMatrixPMF Ξ =
      (indepVecPMF fun i : Fin n ↦ indepVecPMF fun j : Fin k ↦ Ξ i j).map Matrix.of := rfl

/-- Pointwise evaluation of `indepEntryMatrixPMF` as the product of entry probabilities. -/
@[simp, grind =]
theorem indepEntryMatrixPMF_apply {R : Type*} {n k : ℕ} (Ξ : Fin n → Fin k → PMF R)
    (A : Matrix (Fin n) (Fin k) R) :
    indepEntryMatrixPMF Ξ A = ∏ i : Fin n, ∏ j : Fin k, Ξ i j (A i j) := by
  classical
  rw [indepEntryMatrixPMF_def, PMF.map_apply, tsum_eq_single A.row]
  · have hrow : Matrix.of A.row = A := rfl
    simp [hrow]
  · intro g hg; simp [show A ≠ Matrix.of g from fun h ↦ hg (by subst h; rfl)]

@[grind =]
theorem toProbDist_indepEntryMatrixPMF {R : Type*} {n k : ℕ} (Ξ : Fin n → Fin k → PMF R)
    (A : Matrix (Fin n) (Fin k) R) : (indepEntryMatrixPMF Ξ).toProbDist A =
      ∏ i : Fin n, ∏ j : Fin k, (Ξ i j).toProbDist (A i j) := by
  rw [PMF.toProbDist_apply, indepEntryMatrixPMF_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [ENNReal.toReal_prod]; rfl

/-- When all entry marginals equal `μ`, `indepEntryMatrixPMF` coincides with `iidMatrixPMF`. -/
theorem indepEntryMatrixPMF_const {R : Type*} (n k : ℕ) (μ : PMF R) :
    indepEntryMatrixPMF (fun (_ : Fin n) (_ : Fin k) ↦ μ) = iidMatrixPMF n k μ := by
  ext A; rw [indepEntryMatrixPMF_apply, iidMatrixPMF_apply]

private lemma indepEntryMatrixPMF_eq_map_cols {R : Type*} {n k : ℕ} (Ξ : Fin n → Fin k → PMF R) :
    indepEntryMatrixPMF Ξ = (indepVecPMF fun j : Fin k ↦ indepVecPMF fun i : Fin n ↦ Ξ i j).map
      (fun cols ↦ Matrix.of fun i j ↦ cols j i) := by
  classical
  ext A; rw [indepEntryMatrixPMF_apply, PMF.map_apply, tsum_eq_single (fun j i ↦ A i j)]
  · simp only [show (Matrix.of fun i j ↦ A i j) = A from Matrix.ext fun _ _ ↦ rfl,
      ↓reduceIte, indepVecPMF_apply]; exact Finset.prod_comm
  · intro cols hcols; simp [show A ≠ Matrix.of (fun i j ↦ cols j i) from fun h ↦
      hcols <| funext fun j ↦ funext fun i ↦ by simpa using (congr_fun (congr_fun h i) j).symm]

/-- Distribution of the sum `A + B` of two independent random matrices `A ~ P` and `B ~ Q`. -/
noncomputable def pmfMatrixAdd {R : Type*} [Add R] {n k : ℕ}
    (P Q : PMF (Matrix (Fin n) (Fin k) R)) : PMF (Matrix (Fin n) (Fin k) R) :=
  P.bind fun A ↦ Q.map fun B ↦ A + B

lemma pmfMatrixAdd_def {R : Type*} [Add R] {n k : ℕ} (P Q : PMF (Matrix (Fin n) (Fin k) R)) :
    pmfMatrixAdd P Q = P.bind fun A ↦ Q.map fun B ↦ A + B := rfl

lemma pmfMatrixAdd_eq_addConv {R : Type*} [Add R] {n k : ℕ}
    (P Q : PMF (Matrix (Fin n) (Fin k) R)) : pmfMatrixAdd P Q = P.addConv Q :=
  (addConv_eq_bind P Q).symm

/-- Adding two independent entrywise-independent random matrices convolves their entry marginals. -/
theorem pmfMatrixAdd_indepEntryMatrixPMF {R : Type*} [AddCommMonoid R] {n k : ℕ}
    (Ξ₁ Ξ₂ : Fin n → Fin k → PMF R) :
    pmfMatrixAdd (indepEntryMatrixPMF Ξ₁) (indepEntryMatrixPMF Ξ₂) =
      indepEntryMatrixPMF (fun i j ↦ (Ξ₁ i j).addConv (Ξ₂ i j)) := by
  rw [pmfMatrixAdd_eq_addConv, indepEntryMatrixPMF_def, indepEntryMatrixPMF_def,
    indepEntryMatrixPMF_def,
    show (indepVecPMF fun i ↦ indepVecPMF fun j ↦ (Ξ₁ i j).addConv (Ξ₂ i j)) =
      (indepVecPMF fun i ↦ indepVecPMF (Ξ₁ i)).addConv
        (indepVecPMF fun i ↦ indepVecPMF (Ξ₂ i)) from
      (congr_arg indepVecPMF (funext fun i ↦ (addConv_indepVecPMF (Ξ₁ i) (Ξ₂ i)).symm)).trans
        (addConv_indepVecPMF _ _).symm]
  exact (PMF.map_addConv_hom (fun _ _ ↦ rfl) _ _).symm

section ColFactorization
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

private noncomputable def pmfIndepLinComb {n : ℕ} (m : Fin n → M) (ν : Fin n → PMF R) : PMF M :=
  (indepVecPMF ν).map fun v ↦ ∑ i : Fin n, v i • m i

private lemma pmfIndepLinComb_addConv {n : ℕ} (m : Fin n → M) (ν₁ ν₂ : Fin n → PMF R) :
    pmfIndepLinComb m (fun i ↦ (ν₁ i).addConv (ν₂ i)) =
      (pmfIndepLinComb m ν₁).addConv (pmfIndepLinComb m ν₂) := by
  rw [pmfIndepLinComb, pmfIndepLinComb, pmfIndepLinComb, ← addConv_indepVecPMF]
  exact PMF.map_addConv_hom
    (fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]) _ _

/-- Column-independence factorization of `probMatrixKer` for `indepEntryMatrixPMF Ξ`. -/
theorem probMatrixKer_indepEntryMatrixPMF {n k : ℕ} (Ξ : Fin n → Fin k → PMF R)
    (f : (Fin n → R) →ₗ[R] M) : probMatrixKer (indepEntryMatrixPMF Ξ) f =
      ∏ j : Fin k, ((indepVecPMF fun i : Fin n ↦ Ξ i j).map
        (fun v ↦ ∑ i : Fin n, v i • f (Pi.single i 1))).toProbDist 0 := by
  rw [probMatrixKer_eq_toProbDist_map_cols, indepEntryMatrixPMF_eq_map_cols, PMF.map_comp]
  have hcomp : ((fun (A : Matrix (Fin n) (Fin k) R) (j : Fin k) ↦ f (A.col j)) ∘
        fun cols : Fin k → Fin n → R ↦ Matrix.of fun i j ↦ cols j i) =
      fun (cols : Fin k → Fin n → R) (j : Fin k) ↦ ∑ i : Fin n, cols j i • f (Pi.single i 1) := by
    ext cols j; exact linearMap_col_eq_sum_smul f (Matrix.of fun i b ↦ cols b i) j
  rw [hcomp, indepVecPMF_map_coord (fun j : Fin k ↦ indepVecPMF fun i : Fin n ↦ Ξ i j)
    (fun _ (v : Fin n → R) ↦ ∑ i : Fin n, v i • f (Pi.single i 1)), PMF.toProbDist_apply,
    indepVecPMF_apply, ENNReal.toReal_prod]; rfl

/-- For `iidMatrixPMF n k μ`, `probMatrixKer` equals `((pmfLinComb m μ).toProbDist 0) ^ k`. -/
theorem probMatrixKer_iidMatrixPMF {n k : ℕ} (μ : PMF R) (f : (Fin n → R) →ₗ[R] M) :
    probMatrixKer (iidMatrixPMF n k μ) f =
      ((pmfLinComb (fun i ↦ f (Pi.single i 1)) μ).toProbDist 0) ^ k := by
  rw [← indepEntryMatrixPMF_const, probMatrixKer_indepEntryMatrixPMF]
  simp only [indepVecPMF_const, ← pmfLinComb_def, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Upper bound on `probMatrixKer (iidMatrixPMF n k μ) f` by `pmfLinfNorm ^ k`. -/
theorem probMatrixKer_iidMatrixPMF_le_pmfLinfNorm_pow {n k : ℕ} (μ : PMF R)
    (f : (Fin n → R) →ₗ[R] M) : probMatrixKer (iidMatrixPMF n k μ) f ≤
      pmfLinfNorm (pmfLinComb (fun i ↦ f (Pi.single i 1)) μ) ^ k :=
  probMatrixKer_iidMatrixPMF μ f ▸
    pow_le_pow_left₀ (PMF.toProbDist_nonneg _ _) (le_pmfLinfNorm _ 0) k
end ColFactorization

/-- Adding an independent `indepEntryMatrixPMF Ξ` preserves the `pmfLinfNorm ^ k` bound. -/
theorem probMatrixKer_pmfMatrixAdd_le_pmfLinfNorm_pow {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {n k : ℕ} (μ : PMF R) (Ξ : Fin n → Fin k → PMF R) (f : (Fin n → R) →ₗ[R] M) :
    probMatrixKer (pmfMatrixAdd (iidMatrixPMF n k μ) (indepEntryMatrixPMF Ξ)) f ≤
      pmfLinfNorm (pmfLinComb (fun i ↦ f (Pi.single i 1)) μ) ^ k := by
  let m : Fin n → M := fun i ↦ f (Pi.single i 1)
  rw [← indepEntryMatrixPMF_const n k μ, pmfMatrixAdd_indepEntryMatrixPMF,
    probMatrixKer_indepEntryMatrixPMF]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ PMF.toProbDist_nonneg _ _) fun j _ ↦ ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  change (pmfIndepLinComb m (fun i ↦ μ.addConv (Ξ i j))).toProbDist 0 ≤ pmfLinfNorm _
  rw [pmfIndepLinComb_addConv, show pmfIndepLinComb m (fun _ ↦ μ) = pmfLinComb m μ by
    rw [pmfIndepLinComb, indepVecPMF_const, pmfLinComb_def]]
  exact (le_pmfLinfNorm _ 0).trans (pmfLinfNorm_pmfAddConv_le_left _ _)

private lemma surjLargeDevSum_le_spanning_of_le {R M : Type*} [Semiring R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] {n k : ℕ} (P : PMF (Matrix (Fin n) (Fin k) R))
    (μ : PMF R) (ε₀ : ℝ) (hle : ∀ f : (Fin n → R) →ₗ[R] M,
      probMatrixKer P f ≤ pmfLinfNorm (pmfLinComb (fun i ↦ f (Pi.single i 1)) μ) ^ k) :
    surjLargeDevSum P M ε₀ ≤ spanningLinCombLargeDevSum R M μ ε₀ n k := by
  classical
  cases nonempty_fintype R; cases nonempty_fintype M
  have _ : Finite ((Fin n → R) →ₗ[R] M) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  cases nonempty_fintype ((Fin n → R) →ₗ[R] M)
  rw [surjLargeDevSum_def, spanningLinCombLargeDevSum_def,
    ← (surjLinearMapEquivSpanningTuple R M n).tsum_eq, tsum_fintype, tsum_fintype]
  exact Finset.sum_le_sum fun f _ ↦ max_le_max_right 0 (sub_le_sub_right (hle f.1) _)

/-- Reduction from `surjLargeDevSum` of `pmfMatrixAdd` to `spanningLinCombLargeDevSum`. -/
theorem surjLargeDevSum_pmfMatrixAdd_le_spanningLinCombLargeDevSum {R M : Type*} [Semiring R]
    [Finite R] [AddCommGroup M] [Module R M] [Finite M] {n k : ℕ} (μ : PMF R)
    (Ξ : Fin n → Fin k → PMF R) (ε₀ : ℝ) :
    surjLargeDevSum (pmfMatrixAdd (iidMatrixPMF n k μ) (indepEntryMatrixPMF Ξ)) M ε₀ ≤
      spanningLinCombLargeDevSum R M μ ε₀ n k :=
  surjLargeDevSum_le_spanning_of_le _ μ ε₀ (probMatrixKer_pmfMatrixAdd_le_pmfLinfNorm_pow μ Ξ)

/-- Reduction from `surjLargeDevSum (iidMatrixPMF n k μ) M ε₀` to `spanningLinCombLargeDevSum`. -/
theorem surjLargeDevSum_iidMatrixPMF_le_spanningLinCombLargeDevSum {R M : Type*} [Semiring R]
    [Finite R] [AddCommGroup M] [Module R M] [Finite M] {n k : ℕ} (μ : PMF R) (ε₀ : ℝ) :
    surjLargeDevSum (iidMatrixPMF n k μ) M ε₀ ≤ spanningLinCombLargeDevSum R M μ ε₀ n k :=
  surjLargeDevSum_le_spanning_of_le _ μ ε₀ (probMatrixKer_iidMatrixPMF_le_pmfLinfNorm_pow μ)

private lemma mem_support_uniformOfFinite {R : Type*} [Nonempty R] [Finite R] (r : R) :
    r ∈ (uniformOfFinite R).support := (PMF.mem_support_iff _ _).mpr <|
  uniformOfFinite_apply R r ▸ ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- The uniform distribution on a finite local ring satisfies `NotIdealCosetSupported`. -/
theorem notIdealCosetSupported_uniformOfFinite (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] : NotIdealCosetSupported R (uniformOfFinite R) :=
  notIdealCosetSupported_iff_exists_isUnit_sub.mpr
    ⟨0, mem_support_uniformOfFinite 0, 1, mem_support_uniformOfFinite 1, by simp⟩

/-- The uniform distribution on a finite commutative ring satisfies `NotAffineSubringSupported`. -/
theorem notAffineSubringSupported_uniformOfFinite (R : Type*) [CommRing R] [Finite R] :
    NotAffineSubringSupported R (uniformOfFinite R) := fun B hB r₀ u hsub ↦
  hB <| eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨b, hb, hb_eq⟩ := hsub (mem_support_uniformOfFinite (r₀ + (u : R) * x))
    have hxb : b = x := by
      simpa [← mul_assoc] using congr_arg (((u⁻¹ : Rˣ) : R) * ·) (add_left_cancel hb_eq)
    exact hxb ▸ hb

private lemma addConv_uniformOfFinite_right {G : Type*} [AddCommGroup G] [Finite G] (μ : PMF G) :
    μ.addConv (uniformOfFinite G) = uniformOfFinite G := by
  ext g; rw [PMF.addConv_apply, uniformOfFinite_apply]
  simp_rw [uniformOfFinite_apply]; rw [ENNReal.tsum_mul_right]; simp

private lemma addConv_pure_zero_right_aux {G : Type*} [AddCommMonoid G] (μ : PMF G) :
    μ.addConv (PMF.pure 0) = μ := by
  rw [PMF.addConv_pure_right, show (fun x : G ↦ x + 0) = id from funext add_zero, PMF.map_id]

section MixedEntry
variable {R : Type*} [Nonempty R] [Finite R] {n k : ℕ}

/-- Random matrix distribution obtained from `iidMatrixPMF n k μ` by replacing entries in
`U : Set (Fin n × Fin k)` with independent `uniformOfFinite R` random variables. -/
noncomputable def mixedEntryMatrixPMF (μ : PMF R) (U : Set (Fin n × Fin k)) :
    PMF (Matrix (Fin n) (Fin k) R) :=
  let _ := Classical.propDecidable
  indepEntryMatrixPMF fun i j ↦ if (i, j) ∈ U then uniformOfFinite R else μ

lemma mixedEntryMatrixPMF_def (μ : PMF R) (U : Set (Fin n × Fin k)) [DecidablePred (· ∈ U)] :
    mixedEntryMatrixPMF μ U =
      indepEntryMatrixPMF fun i j ↦ if (i, j) ∈ U then uniformOfFinite R else μ := by
  change indepEntryMatrixPMF _ = indepEntryMatrixPMF _
  refine congr_arg indepEntryMatrixPMF (funext fun i ↦ funext fun j ↦ ?_)
  by_cases h : (i, j) ∈ U <;> simp [h]

/-- Pointwise evaluation of `mixedEntryMatrixPMF` across coordinates in and outside `U`. -/
@[simp, grind =]
theorem mixedEntryMatrixPMF_apply (μ : PMF R) (U : Set (Fin n × Fin k)) [DecidablePred (· ∈ U)]
    (A : Matrix (Fin n) (Fin k) R) : mixedEntryMatrixPMF μ U A = ∏ i : Fin n, ∏ j : Fin k,
      if (i, j) ∈ U then (Nat.card R : ℝ≥0∞)⁻¹ else μ (A i j) := by
  rw [mixedEntryMatrixPMF_def, indepEntryMatrixPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : (i, j) ∈ U <;> simp [h]

@[simp] lemma mixedEntryMatrixPMF_empty (μ : PMF R) :
    mixedEntryMatrixPMF μ (∅ : Set (Fin n × Fin k)) = iidMatrixPMF n k μ := by
  classical ext A; simp

@[simp] lemma mixedEntryMatrixPMF_univ (μ : PMF R) :
    mixedEntryMatrixPMF μ (Set.univ : Set (Fin n × Fin k)) = haarMatrixPMF R n k := by
  classical ext A; simp only [mixedEntryMatrixPMF_apply, Set.mem_univ, ↓reduceIte,
    haarMatrixPMF_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
end MixedEntry

/-- Decomposing `mixedEntryMatrixPMF μ U` as `pmfMatrixAdd` of `iidMatrixPMF n k μ` and an
independent matrix whose entries are `uniformOfFinite R` on `U` and `0` outside `U`. -/
theorem mixedEntryMatrixPMF_eq_pmfMatrixAdd {R : Type*} [AddCommGroup R] [Finite R] {n k : ℕ}
    (μ : PMF R) (U : Set (Fin n × Fin k)) [DecidablePred (· ∈ U)] :
    mixedEntryMatrixPMF μ U = pmfMatrixAdd (iidMatrixPMF n k μ)
      (indepEntryMatrixPMF fun i j ↦ if (i, j) ∈ U then uniformOfFinite R else PMF.pure 0) := by
  rw [← indepEntryMatrixPMF_const n k μ, pmfMatrixAdd_indepEntryMatrixPMF, mixedEntryMatrixPMF_def]
  congr 1; ext i j; by_cases h : (i, j) ∈ U
  · simp only [h, ↓reduceIte, addConv_uniformOfFinite_right]
  · simp only [h, ↓reduceIte, addConv_pure_zero_right_aux]

/-- Upper bound on `surjLargeDevSum (mixedEntryMatrixPMF μ U)` by `spanningLinCombLargeDevSum`. -/
theorem surjLargeDevSum_mixedEntryMatrixPMF_le_spanningLinCombLargeDevSum {R M : Type*}
    [Ring R] [Finite R] [AddCommGroup M] [Module R M] [Finite M] {n k : ℕ}
    (μ : PMF R) (U : Set (Fin n × Fin k)) (ε₀ : ℝ) :
    surjLargeDevSum (mixedEntryMatrixPMF μ U) M ε₀ ≤ spanningLinCombLargeDevSum R M μ ε₀ n k := by
  classical rw [mixedEntryMatrixPMF_eq_pmfMatrixAdd]
  exact surjLargeDevSum_pmfMatrixAdd_le_spanningLinCombLargeDevSum μ _ ε₀

end IndepEntryAndMatrixConv

/-! ### 3. Uniform Fourier gap, affine normalization, and the fundamental moment inequality -/

section FundamentalMomentInequality

private lemma norm_one_add_lt_two {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) : ‖(1 : ℂ) + z‖ < 2 := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    have h := Complex.normSq_eq_norm_sq z; rw [hz1, one_pow] at h
    simpa [Complex.normSq_apply] using h
  have hre : z.re < 1 := lt_of_le_of_ne ((Complex.re_le_norm z).trans_eq hz1) fun hre1 ↦ hzne <|
    Complex.ext (by simpa using hre1) (by simp only [Complex.one_im]; nlinarith)
  have hlt : ‖(1 : ℂ) + z‖ ^ 2 < 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp only [Complex.normSq_apply, Complex.add_re,
      Complex.one_re, Complex.add_im, Complex.one_im, zero_add]; nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) + z)]

private lemma pmfFourierCoeff_map_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] (f : G →+ H) (ζ : PMF G) (ψ : AddChar H ℂ) :
    pmfFourierCoeff (ζ.map f) ψ = pmfFourierCoeff ζ (ψ.compAddMonoidHom f) := by
  classical
  cases nonempty_fintype G; cases nonempty_fintype H
  rw [pmfFourierCoeff_eq_sum, pmfFourierCoeff_eq_sum, toProbDist_map]
  simp_rw [signedPushforward_apply, tsum_fintype, Complex.ofReal_sum, Finset.sum_mul,
    show ∀ y : H, ∑ x : {x : G // f x = y}, (ζ.toProbDist x.1 : ℂ) * ψ y =
      ∑ x : {x : G // f x = y}, (ζ.toProbDist x.1 : ℂ) * ψ (f x.1) from
      fun _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [x.2],
    ← Fintype.sum_sigma (f := fun p : (Σ y : H, {x : G // f x = y}) ↦
      (ζ.toProbDist p.2.1 : ℂ) * ψ (f p.2.1))]
  exact (Equiv.sigmaFiberEquiv f).sum_comp fun x : G ↦ (ζ.toProbDist x : ℂ) * ψ (f x)

private lemma cnorm_add_le {a b : ℂ} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) : ‖a + b‖ ≤ x + y :=
  (norm_add_le a b).trans (add_le_add ha hb)

/-- Uniform Fourier gap exponent depending only on `R`, `M`, `ε > 0`, and `α₀ > 0`. -/
theorem exists_fourier_gap_nat_of_minNonzeroModProb {R M : Type*} [CommRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] {ε α₀ : ℝ} (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ T : ℕ, 0 < T ∧ ∀ (μ : PMF R), (0 : R) ∈ μ.support → α₀ ≤ minNonzeroModProb R M μ →
      ∀ (x : M) (ψ : AddChar M ℂ), pmfFourierCoeff (μ.map (· • x)) ψ = 1 ∨
        ‖pmfFourierCoeff (μ.map (· • x)) ψ‖ < (ε / (Nat.card M : ℝ)) ^ ((T : ℝ)⁻¹) := by
  classical
  let Q := R ⧸ Module.annihilator R M; let π := Ideal.Quotient.mk (Module.annihilator R M)
  have _ : Finite Q := Finite.of_surjective _ Ideal.Quotient.mk_surjective; cases nonempty_fintype Q
  have hfactor (μ : PMF R) (x : M) (ψ : AddChar M ℂ) : ∃ φ : AddChar Q ℂ,
      pmfFourierCoeff (μ.map (· • x)) ψ = pmfFourierCoeff (μ.map π) φ :=
    let l : Q →+ M := QuotientAddGroup.lift (Module.annihilator R M).toAddSubgroup
      { toFun := (· • x), map_zero' := zero_smul R x, map_add' := fun a b ↦ add_smul a b x }
      fun r hr ↦ (Module.mem_annihilator.mp hr) x
    ⟨ψ.compAddMonoidHom l, by
      rw [show μ.map (· • x) = (μ.map π).map l by rw [PMF.map_comp]; rfl,
        pmfFourierCoeff_map_addMonoidHom]⟩
  let pairs : Finset (AddChar Q ℂ × Q) := Finset.univ.filter fun p ↦ p.1 p.2 ≠ 1
  by_cases hne : pairs.Nonempty
  · let vals : Finset ℝ := pairs.image fun p ↦ ‖(1 : ℂ) + p.1 p.2‖
    let cM : ℝ := vals.max' (hne.image _)
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem vals (hne.image _))
    have hcM_lt : cM < 2 := by
      change vals.max' (hne.image _) < 2; rw [← hp₀_eq]
      exact norm_one_add_lt_two (p₀.1.norm_apply p₀.2) (Finset.mem_filter.mp hp₀).2
    let r : ℝ := max 0 (1 - α₀ * (2 - cM))
    have hr_nn : 0 ≤ r := le_max_left _ _; have hr_lt : r < 1 := max_lt zero_lt_one (by nlinarith)
    obtain ⟨T₀, hT₀⟩ := exists_pow_lt_of_lt_one
      (div_pos hε (Nat.cast_pos.mpr (Nat.card_pos (α := M)))) hr_lt
    refine ⟨T₀ + 1, Nat.succ_pos T₀, fun μ h0 hα x ψ ↦ ?_⟩
    obtain ⟨φ, hφ_eq⟩ := hfactor μ x ψ; rw [hφ_eq]; let ν := μ.map π
    by_cases h1 : pmfFourierCoeff ν φ = 1
    · exact Or.inl h1
    · right
      have hnotall : ¬ ∀ q ∈ ν.support, φ q = 1 := mt (pmfFourierCoeff_eq_one_iff ν φ).mpr h1
      push Not at hnotall; obtain ⟨q, hq_supp, hφq_ne⟩ := hnotall
      have hq_er : q ∈ (Finset.univ : Finset Q).erase 0 := Finset.mem_erase.mpr
        ⟨fun hq0 ↦ hφq_ne (hq0 ▸ φ.map_zero_eq_one), Finset.mem_univ q⟩
      have hα0 : α₀ ≤ ν.toProbDist 0 := hα.trans (minNonzeroModProb_le R M μ
        (PMF.support_map _ _ ▸ ⟨0, h0, map_zero π⟩))
      have hαq : α₀ ≤ ν.toProbDist q := hα.trans (minNonzeroModProb_le R M μ hq_supp)
      have hle_cM : ‖(1 : ℂ) + φ q‖ ≤ cM := Finset.le_max' vals _ (Finset.mem_image.mpr
        ⟨(φ, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφq_ne⟩, rfl⟩)
      let rest : Finset Q := (Finset.univ.erase 0).erase q
      have h1sum : ν.toProbDist 0 + ν.toProbDist q + ∑ y ∈ rest, ν.toProbDist y = 1 := by
        have hs : ∑ y : Q, ν.toProbDist y = 1 := ν.sum_toReal_eq_one
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Q)),
          ← Finset.add_sum_erase _ _ hq_er] at hs; linarith
      have hnorm_le_r : ‖pmfFourierCoeff ν φ‖ ≤ r := by
        have htri : ‖pmfFourierCoeff ν φ‖ ≤ α₀ * ‖(1 : ℂ) + φ q‖ + (ν.toProbDist 0 - α₀) +
            (ν.toProbDist q - α₀) + ∑ y ∈ rest, ν.toProbDist y := by
          rw [pmfFourierCoeff_eq_sum,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Q)),
            ← Finset.add_sum_erase _ _ hq_er, φ.map_zero_eq_one, show
            (ν.toProbDist 0 : ℂ) * 1 + ((ν.toProbDist q : ℂ) * φ q +
              ∑ y ∈ rest, (ν.toProbDist y : ℂ) * φ y) = (α₀ : ℂ) * ((1 : ℂ) + φ q) +
              ((ν.toProbDist 0 - α₀ : ℝ) : ℂ) + ((ν.toProbDist q - α₀ : ℝ) : ℂ) * φ q +
              ∑ y ∈ rest, (ν.toProbDist y : ℂ) * φ y by push_cast; ring]
          exact cnorm_add_le (cnorm_add_le (cnorm_add_le
            (by rw [norm_mul, Complex.norm_of_nonneg hα₀.le])
            (by rw [Complex.norm_of_nonneg (sub_nonneg.mpr hα0)]))
            (by rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hαq), φ.norm_apply, mul_one]))
            ((norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun y _ ↦ by
              rw [norm_mul, Complex.norm_of_nonneg (ν.toProbDist_nonneg y), φ.norm_apply, mul_one])
        exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_left hle_cM hα₀.le])
      have hpow : ‖pmfFourierCoeff ν φ‖ ^ (T₀ + 1) < ε / (Nat.card M : ℝ) :=
        ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le_r _).trans_eq (pow_succ r T₀)).trans_lt
          ((mul_le_mul_of_nonneg_left hr_lt.le (pow_nonneg hr_nn _)).trans_lt (by rwa [mul_one]))
      have hTpos : (0 : ℝ) < ((T₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T₀)
      rw [show ‖pmfFourierCoeff ν φ‖ = (‖pmfFourierCoeff ν φ‖ ^ (T₀ + 1)) ^ ((T₀ + 1 : ℕ) : ℝ)⁻¹ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hTpos.ne',
          Real.rpow_one]]
      exact Real.rpow_lt_rpow (pow_nonneg (norm_nonneg _) _) hpow (inv_pos.mpr hTpos)
  · refine ⟨1, one_pos, fun μ _ _ x ψ ↦ Or.inl ?_⟩
    obtain ⟨φ, hφ_eq⟩ := hfactor μ x ψ; rw [hφ_eq, pmfFourierCoeff_eq_one_iff]; intro q _
    by_contra hne1; exact hne ⟨(φ, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩⟩

/-- Pushing `μ` modulo `Module.annihilator R M` cannot decrease the minimal nonzero probability. -/
theorem minNonzeroEntryProb_le_minNonzeroModProb {R M : Type*} [CommRing R] [Finite R]
    [AddCommGroup M] [Module R M] (μ : PMF R) :
    minNonzeroEntryProb μ ≤ minNonzeroModProb R M μ := by
  classical
  let π := Ideal.Quotient.mk (Module.annihilator R M)
  have _ : Finite (R ⧸ Module.annihilator R M) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  cases nonempty_fintype R
  rw [minNonzeroModProb_def, minNonzeroEntryProb_def]
  obtain ⟨r₀, hr₀⟩ := μ.support_nonempty
  refine le_csInf ⟨_, ⟨π r₀, PMF.support_map _ _ ▸ ⟨r₀, hr₀, rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [PMF.support_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
  refine (minNonzeroEntryProb_le μ hr).trans ?_
  rw [toProbDist_map, signedPushforward_apply, tsum_fintype]
  exact Finset.single_le_sum (f := fun x : {x : R // π x = π r} ↦ μ.toProbDist x.1)
    (fun x _ ↦ μ.toProbDist_nonneg x.1) (Finset.mem_univ ⟨r, rfl⟩)

private lemma pow_le_pow_natAbs_mul_pow {b p : ℝ} (hb_pos : 0 < b) (hb_le1 : b ≤ 1)
    (hp_ge1 : 1 ≤ p) (hp_inv_le_b : p⁻¹ ≤ b) {a c : ℕ} {w : ℤ} (hw : (a : ℤ) = w + (c : ℤ)) :
    b ^ a ≤ p ^ w.natAbs * b ^ c := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp_ge1
  rw [← zpow_natCast b a, ← zpow_natCast b c, hw, zpow_add₀ hb_pos.ne']
  refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hb_pos.le _)
  rcases le_or_gt 0 w with hw0 | hw0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hw0; rw [zpow_natCast]
    exact (pow_le_one₀ hb_pos.le hb_le1).trans (one_le_pow₀ hp_ge1)
  · conv_lhs => rw [show w = -(w.natAbs : ℤ) by omega]
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le)
      ((inv_le_comm₀ hb_pos hp_pos).mpr hp_inv_le_b) _

private noncomputable abbrev resChar (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  ringChar (IsLocalRing.ResidueField R)

private lemma resChar_beta_bounds {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] (μ : PMF R) :
    0 < (resChar R : ℝ) ∧ 1 ≤ (resChar R : ℝ) ∧ (resChar R : ℝ)⁻¹ ≤ 1 - betaParam R μ ∧
      0 < 1 - betaParam R μ ∧ 1 - betaParam R μ ≤ 1 := by
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  have hp : (resChar R).Prime := CharP.prime_ringChar (IsLocalRing.ResidueField R)
  have hp_pos : (0 : ℝ) < (resChar R : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (resChar R : ℝ) := by exact_mod_cast hp.one_lt.le
  have hb_eq : 1 - betaParam R μ = maxEntryBound R μ := by simp [betaParam_def]
  have hp_inv : (resChar R : ℝ)⁻¹ ≤ 1 - betaParam R μ := hb_eq ▸ le_max_right _ _
  exact ⟨hp_pos, hp_ge1, hp_inv, lt_of_lt_of_le (inv_pos.mpr hp_pos) hp_inv,
    hb_eq ▸ max_le (pmfLinfNorm_le_one _) (inv_le_one_of_one_le₀ hp_ge1)⟩

/-- Invariance of `spanningLinCombLargeDevSum` under affine rescalings `r ↦ u * r + r₀` of `μ`. -/
theorem spanningLinCombLargeDevSum_map_affine {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (μ : PMF R) (u : Rˣ) (r₀ : R) (ε₀ : ℝ) (n k : ℕ) :
    spanningLinCombLargeDevSum R M (μ.map fun r ↦ (u : R) * r + r₀) ε₀ n k =
      spanningLinCombLargeDevSum R M μ ε₀ n k := by
  simp_rw [spanningLinCombLargeDevSum_def, pmfLinfNorm_pmfLinComb_map_affine]

/-- Affine $(0, 1)$-normalization of `μ` preserving `betaParam`, `minNonzeroModProb`, and
`spanningLinCombLargeDevSum`. -/
theorem exists_zero_one_mem_support_eq_spanningLinCombLargeDevSum {R M : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [AddCommGroup M] [Module R M] {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ) :
    ∃ μ' : PMF R, (0 : R) ∈ μ'.support ∧ (1 : R) ∈ μ'.support ∧ Subring.closure μ'.support = ⊤ ∧
      betaParam R μ' = betaParam R μ ∧ minNonzeroModProb R M μ' = minNonzeroModProb R M μ ∧
      ∀ (ε₀ : ℝ) (n k : ℕ),
        spanningLinCombLargeDevSum R M μ' ε₀ n k = spanningLinCombLargeDevSum R M μ ε₀ n k := by
  obtain ⟨r₀, u, h0, h1, _, _, hgen⟩ := exists_affine_normalization_zero_one hI hB
  let μ' := μ.map fun r ↦ ((u⁻¹ : Rˣ) : R) * (r - r₀)
  have hfun : (fun r : R ↦ ((u⁻¹ : Rˣ) : R) * (r - r₀)) =
      (fun r : R ↦ ((u⁻¹ : Rˣ) : R) * r + -(((u⁻¹ : Rˣ) : R) * r₀)) := funext fun r ↦ by ring
  refine ⟨μ', h0, h1, hgen, by dsimp [μ']; rw [hfun]; exact betaParam_map_affine μ u⁻¹ _,
    by dsimp [μ']; rw [hfun]; exact minNonzeroModProb_map_affine μ u⁻¹ _, fun ε₀ n k ↦ ?_⟩
  dsimp [μ']; rw [hfun]; exact spanningLinCombLargeDevSum_map_affine μ u⁻¹ _ _ _ _

private lemma exists_eps_mul_lt_one {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) :
    ∃ ε' > 0, 0 < (1 - betaParam R μ) * (1 + ε') ∧ (1 - betaParam R μ) * (1 + ε') < 1 := by
  let b : ℝ := 1 - betaParam R μ
  have hb_pos : 0 < b := (resChar_beta_bounds μ).2.2.2.1
  have hb_lt1 : b < 1 := by linarith [betaParam_pos hI]
  refine ⟨(1 - b) / (2 * b), div_pos (sub_pos.mpr hb_lt1) (mul_pos two_pos hb_pos), ?_⟩
  have hθ : b * (1 + (1 - b) / (2 * b)) = (1 + b) / 2 := by field_simp [hb_pos.ne']; ring
  exact ⟨by linarith, by linarith⟩

section LocalRingMomentBounds
variable {R M : Type*} [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup M] [Module R M]
  [Finite M]

/-- Uniform $\mathcal{C}_3$ bound depending only on `R`, `M`, `u`, `ε > 0`, and `α₀ > 0`. -/
theorem sum_tupleClassC3_pmfLinfNorm_pow_le_of_minNonzeroModProb (u : ℤ) {ε α₀ : ℝ}
    (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), α₀ ≤ minNonzeroModProb R M μ → (0 : R) ∈ μ.support →
      (1 : R) ∈ μ.support → Subring.closure μ.support = ⊤ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      (∑' m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k) ≤
        C * (1 + ε) ^ (2 * (n : ℤ) + u) * (1 - betaParam R μ) ^ k := by
  classical
  let p := resChar R
  obtain ⟨hp_pos, hp_ge1, -⟩ := resChar_beta_bounds (Classical.arbitrary R |> PMF.pure)
  obtain ⟨T, hTpos, hT⟩ := exists_fourier_gap_nat_of_minNonzeroModProb (R := R) (M := M) hε hα₀
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := card_combinatorialSet_le (R := R) (M := M) hε T
  obtain ⟨C₂, _, hC₂⟩ := card_combinatorialSet_le_of_not_submodule (R := R) (M := M) hε T
  let Ccomb : ℝ := max C₁ C₂
  have hCcomb_pos : 0 < Ccomb := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  let C : ℝ := (Nat.card (AddSubgroup M) : ℝ) * Ccomb * (Nat.card M : ℝ) ^ u.natAbs *
    (p : ℝ) ^ u.natAbs
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < (Nat.card (AddSubgroup M) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have : (0 : ℝ) < (Nat.card M : ℝ) := Nat.cast_pos.mpr Nat.card_pos; positivity
  refine ⟨C, hC_pos, fun μ hα h0 h1 hgen n k hkn ↦ ?_⟩
  cases nonempty_fintype M; have _ : Fintype (AddSubgroup M) := Fintype.ofFinite _
  have _ : Fintype (tupleClassC3 R M μ ε n) := Subtype.fintype _; rw [tsum_fintype]
  let b := 1 - betaParam R μ
  obtain ⟨-, -, hp_inv_le_b, hb_pos, hb_le1⟩ := resChar_beta_bounds μ
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have h1e_zpow : (1 + ε) ^ n * (1 + ε) ^ k = (1 + ε) ^ (2 * (n : ℤ) + u) := by
    rw [← zpow_natCast (1 + ε) n, ← zpow_natCast (1 + ε) k, ← zpow_add₀ h1e_pos.ne', hkn]
    congr 1; ring
  have hbn_le : b ^ n ≤ (p : ℝ) ^ u.natAbs * b ^ k := Int.natAbs_neg u ▸
    pow_le_pow_natAbs_mul_pow hb_pos hb_le1 hp_ge1 hp_inv_le_b (by omega : (n : ℤ) = -u + (k : ℤ))
  have hpi_pow (π : AddSubgroup M) : (Nat.card π : ℝ) ^ n / (Nat.card π : ℝ) ^ k ≤
      (Nat.card M : ℝ) ^ u.natAbs := by
    have hpi_pos : (0 : ℝ) < (Nat.card π : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [← zpow_natCast (Nat.card π : ℝ) n, ← zpow_natCast (Nat.card π : ℝ) k,
      ← zpow_sub₀ hpi_pos.ne', hkn, sub_add_cancel_left]
    exact ((zpow_le_zpow_right₀ (by exact_mod_cast Nat.card_pos)
      (Int.le_natAbs.trans_eq (by rw [Int.natAbs_neg]))).trans_eq (zpow_natCast _ _)).trans
      (pow_le_pow_left₀ hpi_pos.le (by exact_mod_cast AddSubgroup.card_le_card_addGroup (H := π)) _)
  let isMod (π : AddSubgroup M) : Prop := ∃ N : Submodule R M, N.toAddSubgroup = π
  let bound (π : AddSubgroup M) : ℝ := if isMod π then (b * (1 + ε) / (Nat.card π : ℝ)) ^ k
    else ((1 - minNonzeroModProb R M μ) * (1 + ε) / (Nat.card π : ℝ)) ^ k
  have hα_nn : 0 ≤ 1 - minNonzeroModProb R M μ := sub_nonneg.mpr (minNonzeroModProb_le_one R M μ)
  have hbd_nn (π : AddSubgroup M) : 0 ≤ bound π := by dsimp [bound]; split_ifs <;> positivity
  let inComb (π : AddSubgroup M) (m : Fin n → M) : Prop := badSupportCount m μ π ≤ T * Nat.card M
  have hsum_le : ∑ m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k ≤
      ∑ π : AddSubgroup M, (Nat.card {m : Fin n → M // inComb π m} : ℝ) * bound π :=
    calc ∑ m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k
        ≤ ∑ m : tupleClassC3 R M μ ε n, ∑ π : AddSubgroup M,
            if inComb π m.1 then bound π else 0 := Finset.sum_le_sum fun m _ ↦ by
          obtain ⟨π₀, hαb, hβb, hcomb_m, _⟩ :=
            exists_subgroup_bound_of_mem_tupleClassC3 h0 h1 hε hTpos (hT μ h0 hα) m.2
          have hpow : pmfLinfNorm (pmfLinComb m.1 μ) ^ k ≤ bound π₀ := by
            dsimp only [bound]; split_ifs with hmod
            · exact pow_le_pow_left₀ (pmfLinfNorm_nonneg _) (hβb hmod) k
            · exact pow_le_pow_left₀ (pmfLinfNorm_nonneg _) hαb k
          have hsel : (if inComb π₀ m.1 then bound π₀ else 0) = bound π₀ :=
            ite_eq_left_iff.mpr fun h ↦ (h hcomb_m).elim
          exact hpow.trans (hsel ▸ Finset.single_le_sum
            (f := fun π : AddSubgroup M ↦ if inComb π m.1 then bound π else 0)
            (fun π _ ↦ by split_ifs <;> [exact hbd_nn π; exact le_rfl]) (Finset.mem_univ π₀))
      _ = ∑ π : AddSubgroup M, ∑ m : tupleClassC3 R M μ ε n,
            if inComb π m.1 then bound π else 0 := Finset.sum_comm
      _ ≤ ∑ π : AddSubgroup M, ∑ m : Fin n → M, if inComb π m then bound π else 0 :=
          Finset.sum_le_sum fun π _ ↦ by
            rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ tupleClassC3 R M μ ε n)) (by simp)
              (fun m : Fin n → M ↦ if inComb π m then bound π else 0)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              split_ifs <;> [exact hbd_nn π; exact le_rfl]
      _ = ∑ π : AddSubgroup M, (Nat.card {m : Fin n → M // inComb π m} : ℝ) * bound π :=
          Finset.sum_congr rfl fun π _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
            congr 1; exact_mod_cast (Fintype.card_subtype _).symm.trans
              (Nat.card_eq_fintype_card (α := {m : Fin n → M // inComb π m})).symm
  have hcombine (π : AddSubgroup M) {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
      (hcomb : (Nat.card {m : Fin n → M // inComb π m} : ℝ) ≤
        Ccomb * (1 + ε) ^ n * ((Nat.card π : ℝ) / d) ^ n)
      (hbd : bound π = (r * (1 + ε) / (Nat.card π : ℝ)) ^ k)
      (hrate : (d⁻¹) ^ n * r ^ k ≤ (p : ℝ) ^ u.natAbs * b ^ k) :
      (Nat.card {m : Fin n → M // inComb π m} : ℝ) * bound π ≤
        Ccomb * (Nat.card M : ℝ) ^ u.natAbs * (p : ℝ) ^ u.natAbs *
          (1 + ε) ^ (2 * (n : ℤ) + u) * b ^ k := by
    rw [hbd]
    calc _ ≤ (Ccomb * (1 + ε) ^ n * ((Nat.card π : ℝ) / d) ^ n) *
            (r * (1 + ε) / (Nat.card π : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = Ccomb * ((Nat.card π : ℝ) ^ n / (Nat.card π : ℝ) ^ k) * ((1 + ε) ^ n * (1 + ε) ^ k) *
            ((d⁻¹) ^ n * r ^ k) := by rw [div_pow, div_pow, mul_pow, inv_pow]; ring
      _ ≤ Ccomb * (Nat.card M : ℝ) ^ u.natAbs * (1 + ε) ^ (2 * (n : ℤ) + u) *
            ((p : ℝ) ^ u.natAbs * b ^ k) := by
          rw [h1e_zpow]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpi_pow π) hCcomb_pos.le) (zpow_nonneg h1e_pos.le _))
            hrate (by positivity) (by positivity)
      _ = _ := by ring
  calc ∑ m : tupleClassC3 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k
      ≤ ∑ π : AddSubgroup M, (Nat.card {m : Fin n → M // inComb π m} : ℝ) * bound π := hsum_le
    _ ≤ ∑ _ : AddSubgroup M, Ccomb * (Nat.card M : ℝ) ^ u.natAbs * (p : ℝ) ^ u.natAbs *
          (1 + ε) ^ (2 * (n : ℤ) + u) * b ^ k := Finset.sum_le_sum fun π _ ↦ by
        by_cases hmod : isMod π
        · refine hcombine π one_pos hb_pos.le ?_ (by simp [bound, b, hmod]) ?_
          · rw [div_one]; exact (hC₁ μ h1 n π).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg h1e_pos.le n))
              (pow_nonneg (Nat.cast_nonneg _) n))
          · simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hp_ge1) (pow_nonneg hb_pos.le k)
        · refine hcombine π hp_pos hα_nn ?_ (by simp [bound, hmod])
            (((mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hp_pos.le) hp_inv_le_b n)
                (pow_le_one₀ hα_nn (by linarith [minNonzeroModProb_pos R M μ]))
                (pow_nonneg hα_nn k) (pow_nonneg hb_pos.le n)).trans_eq (mul_one _)).trans hbn_le)
          exact (hC₂ μ h1 hgen n π fun hsmul ↦ hmod
            ⟨{ carrier := π, add_mem' := π.add_mem, zero_mem' := π.zero_mem,
               smul_mem' := fun r _ hx ↦ hsmul r _ hx }, rfl⟩).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg h1e_pos.le n))
            (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hp_pos.le) n))
    _ = C * (1 + ε) ^ (2 * (n : ℤ) + u) * b ^ k := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        simp only [C]; ring

/-- Master quantitative bound on `spanningLinCombLargeDevSum` over a finite local ring, with
`C > 0` depending only on `R`, `M`, `u`, `ε₀ > 0`, `ε' > 0`, and `α₀ ≤ minNonzeroModProb R M μ`. -/
theorem spanningLinCombLargeDevSum_le_of_minNonzeroModProb (u : ℤ) {ε₀ ε' α₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε' : 0 < ε') (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroModProb R M μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      spanningLinCombLargeDevSum R M μ ε₀ n k ≤ C * ((1 - betaParam R μ) * (1 + ε')) ^ n := by
  classical
  let p := resChar R
  obtain ⟨hp_pos, hp_ge1, -⟩ := resChar_beta_bounds (Classical.arbitrary R |> PMF.pure)
  let ε : ℝ := min (ε₀ / 2) (min 1 (ε' / 7))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (lt_min one_pos (by linarith))
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le7 : 7 * ε ≤ ε' := by
    linarith [(min_le_right (ε₀ / 2) _).trans (min_le_right 1 (ε' / 7))]
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have h1e_sq : (1 + ε) ^ 2 ≤ 1 + ε' := by nlinarith
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := sum_tupleClassC2_pmfLinfNorm_pow_le (R := R) (M := M) u
  obtain ⟨C₃, hC₃_pos, hC₃⟩ :=
    sum_tupleClassC3_pmfLinfNorm_pow_le_of_minNonzeroModProb (R := R) (M := M) u hε_pos hα₀
  let C : ℝ := C₂ + C₃ * (1 + ε) ^ u.natAbs * (p : ℝ) ^ u.natAbs
  refine ⟨C, by positivity, fun μ hI hB hα n k hkn ↦ ?_⟩
  obtain ⟨μ', h0', h1', hgen', hβ_eq, hα_eq, hsum_eq⟩ :=
    exists_zero_one_mem_support_eq_spanningLinCombLargeDevSum (M := M) hI hB
  rw [← hsum_eq ε₀ n k, ← hβ_eq]; cases nonempty_fintype M
  let b := 1 - betaParam R μ'
  obtain ⟨-, -, hp_inv_le_b, hb_pos, hb_le1⟩ := resChar_beta_bounds μ'
  have hsplit : spanningLinCombLargeDevSum R M μ' ε₀ n k ≤
      (∑' m : tupleClassC2 R M μ' ε n, pmfLinfNorm (pmfLinComb m.1 μ') ^ k) +
        (∑' m : tupleClassC3 R M μ' ε n, pmfLinfNorm (pmfLinComb m.1 μ') ^ k) := by
    let g (m : Fin n → M) : ℝ :=
      max (pmfLinfNorm (pmfLinComb m μ') ^ k - ((1 + ε₀) / (Nat.card M : ℝ)) ^ k) 0
    let h (m : Fin n → M) : ℝ := pmfLinfNorm (pmfLinComb m μ') ^ k
    have hh_nn (m : Fin n → M) : 0 ≤ h m := pow_nonneg (pmfLinfNorm_nonneg _) k
    have hg_le_h (m : Fin n → M) : g m ≤ h m :=
      max_le (sub_le_self _ (pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) k)) (hh_nn m)
    have hite_nn (S : Set (Fin n → M)) (m : Fin n → M) : 0 ≤ if m ∈ S then h m else 0 := by
      split_ifs; exacts [hh_nn m, le_rfl]
    have hsub_sum (P : (Fin n → M) → Prop) (f : (Fin n → M) → ℝ) :
        (∑' m : {m : Fin n → M // P m}, f m.1) = ∑ m : Fin n → M, if P m then f m else 0 := by
      have _ : Fintype {m : Fin n → M // P m} := Subtype.fintype _
      rw [tsum_fintype, ← Finset.sum_subtype (Finset.univ.filter P) (by simp) f, Finset.sum_filter]
    rw [spanningLinCombLargeDevSum_def, hsub_sum _ g, hsub_sum (· ∈ tupleClassC2 R M μ' ε n) h,
      hsub_sum (· ∈ tupleClassC3 R M μ' ε n) h, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hspan : Submodule.span R (Set.range m) = ⊤
    · simp only [hspan, ↓reduceIte]
      rcases span_eq_top_subset_tupleClasses h0' ε n hspan with (h1c | h2c) | h3c
      · rw [show g m = 0 from
          max_pmfLinfNorm_pow_sub_eq_zero_of_mem_tupleClassC1 hε_pos.le hε_lt_ε₀ k h1c]
        exact add_nonneg (hite_nn _ m) (hite_nn _ m)
      · simp only [h2c, ↓reduceIte]; exact (hg_le_h m).trans (le_add_of_nonneg_right (hite_nn _ m))
      · simp only [h3c, ↓reduceIte]; exact (hg_le_h m).trans (le_add_of_nonneg_left (hite_nn _ m))
    · simp only [hspan, ↓reduceIte]; exact add_nonneg (hite_nn _ m) (hite_nn _ m)
  have hc2_bound : (∑' m : tupleClassC2 R M μ' ε n, pmfLinfNorm (pmfLinComb m.1 μ') ^ k) ≤
      C₂ * (b * (1 + ε')) ^ n :=
    (hC₂ μ' h0' h1' hgen' ε hε_pos n k hkn).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg h1e_pos.le hp_pos.le) (by
        rw [div_eq_mul_inv, mul_comm (1 + ε) (p : ℝ)⁻¹]
        exact mul_le_mul hp_inv_le_b (by linarith) h1e_pos.le hb_pos.le) n) hC₂_pos.le
  have h1e_zpow_le : (1 + ε) ^ (2 * (n : ℤ) + u) ≤ (1 + ε) ^ u.natAbs * (1 + ε') ^ n := by
    rw [zpow_add₀ h1e_pos.ne', mul_comm ((1 + ε) ^ (2 * (n : ℤ)))]
    exact mul_le_mul ((zpow_le_zpow_right₀ (by linarith) Int.le_natAbs).trans_eq (zpow_natCast _ _))
      (by rw [zpow_mul, zpow_natCast, zpow_ofNat]; exact pow_le_pow_left₀ (by positivity) h1e_sq n)
      (zpow_nonneg h1e_pos.le _) (pow_nonneg h1e_pos.le _)
  have hc3_bound : (∑' m : tupleClassC3 R M μ' ε n, pmfLinfNorm (pmfLinComb m.1 μ') ^ k) ≤
      C₃ * (1 + ε) ^ u.natAbs * (p : ℝ) ^ u.natAbs * (b * (1 + ε')) ^ n :=
    (hC₃ μ' (hα.trans_eq hα_eq.symm) h0' h1' hgen' n k hkn).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left h1e_zpow_le hC₃_pos.le)
        (pow_le_pow_natAbs_mul_pow hb_pos hb_le1 hp_ge1 hp_inv_le_b
          (by omega : (k : ℤ) = u + (n : ℤ)))
        (pow_nonneg hb_pos.le k) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  exact (hsplit.trans (add_le_add hc2_bound hc3_bound)).trans_eq (by simp only [C]; ring)

/-- Quantitative bound on `spanningLinCombLargeDevSum` for a fixed non-degenerate `μ`. -/
theorem spanningLinCombLargeDevSum_le {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {ε₀ ε' : ℝ} (hε₀ : 0 < ε₀) (hε' : 0 < ε') :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      spanningLinCombLargeDevSum R M μ ε₀ n k ≤ C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ := spanningLinCombLargeDevSum_le_of_minNonzeroModProb (R := R) (M := M) u
    hε₀ hε' (minNonzeroModProb_pos R M μ)
  ⟨C, hC_pos, fun n k hkn ↦ hC μ hI hB le_rfl n k hkn⟩

/-- Quantitative fundamental moment inequality with constant `C > 0` depending only on `R`, `M`,
`u`, `ε₀ > 0`, `ε' > 0`, and `α₀ ≤ minNonzeroModProb R M μ`. -/
theorem surjLargeDevSum_iidMatrixPMF_le_of_minNonzeroModProb (u : ℤ) {ε₀ ε' α₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε' : 0 < ε') (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroModProb R M μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      surjLargeDevSum (iidMatrixPMF n k μ) M ε₀ ≤ C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ :=
    spanningLinCombLargeDevSum_le_of_minNonzeroModProb (R := R) (M := M) u hε₀ hε' hα₀
  ⟨C, hC_pos, fun μ hI hB hα n k hkn ↦
    (surjLargeDevSum_iidMatrixPMF_le_spanningLinCombLargeDevSum μ ε₀).trans (hC μ hI hB hα n k hkn)⟩

/-- Quantitative fundamental moment inequality for a non-degenerate entry distribution `μ`. -/
theorem surjLargeDevSum_iidMatrixPMF_le {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {ε₀ ε' : ℝ} (hε₀ : 0 < ε₀) (hε' : 0 < ε') :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      surjLargeDevSum (iidMatrixPMF n k μ) M ε₀ ≤ C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ := surjLargeDevSum_iidMatrixPMF_le_of_minNonzeroModProb (R := R) (M := M) u
    hε₀ hε' (minNonzeroModProb_pos R M μ)
  ⟨C, hC_pos, fun n k hkn ↦ hC μ hI hB le_rfl n k hkn⟩

/-- Qualitative exponential-decay theorem for `surjLargeDevSum (iidMatrixPMF n k μ) M ε₀`. -/
theorem exists_theta_lt_one_surjLargeDevSum_le {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      surjLargeDevSum (iidMatrixPMF n k μ) M ε₀ ≤ C * θ ^ n := by
  obtain ⟨ε', hε', hθ_pos, hθ_lt1⟩ := exists_eps_mul_lt_one hI
  obtain ⟨C, hC_pos, hC⟩ := surjLargeDevSum_iidMatrixPMF_le (M := M) hI hB u hε₀ hε'
  exact ⟨_, C, hθ_pos, hθ_lt1, hC_pos, hC⟩

/-- Uniform-in-`α₀` fundamental moment inequality under independent additive perturbation `Ξ`. -/
theorem surjLargeDevSum_pmfMatrixAdd_le_of_minNonzeroModProb (u : ℤ) {ε₀ ε' α₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε' : 0 < ε') (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroModProb R M μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      ∀ Ξ : Fin n → Fin k → PMF R,
        surjLargeDevSum (pmfMatrixAdd (iidMatrixPMF n k μ) (indepEntryMatrixPMF Ξ)) M ε₀ ≤
          C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ :=
    spanningLinCombLargeDevSum_le_of_minNonzeroModProb (R := R) (M := M) u hε₀ hε' hα₀
  ⟨C, hC_pos, fun μ hI hB hα n k hkn Ξ ↦
    (surjLargeDevSum_pmfMatrixAdd_le_spanningLinCombLargeDevSum μ Ξ ε₀).trans
      (hC μ hI hB hα n k hkn)⟩

/-- Stability of the fundamental moment inequality under adding an independent
entrywise-independent random matrix `indepEntryMatrixPMF Ξ`, with `C > 0` independent of `Ξ`. -/
theorem surjLargeDevSum_pmfMatrixAdd_le {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {ε₀ ε' : ℝ} (hε₀ : 0 < ε₀) (hε' : 0 < ε') :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u → ∀ Ξ : Fin n → Fin k → PMF R,
      surjLargeDevSum (pmfMatrixAdd (iidMatrixPMF n k μ) (indepEntryMatrixPMF Ξ)) M ε₀ ≤
        C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ := spanningLinCombLargeDevSum_le (M := M) hI hB u hε₀ hε'
  ⟨C, hC_pos, fun n k hkn Ξ ↦
    (surjLargeDevSum_pmfMatrixAdd_le_spanningLinCombLargeDevSum μ Ξ ε₀).trans (hC n k hkn)⟩

/-- Uniform-in-`α₀` fundamental moment inequality when any subset `U` of entries is uniformized. -/
theorem surjLargeDevSum_mixedEntryMatrixPMF_le_of_minNonzeroModProb (u : ℤ) {ε₀ ε' α₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε' : 0 < ε') (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroModProb R M μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      ∀ U : Set (Fin n × Fin k), surjLargeDevSum (mixedEntryMatrixPMF μ U) M ε₀ ≤
        C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ :=
    spanningLinCombLargeDevSum_le_of_minNonzeroModProb (R := R) (M := M) u hε₀ hε' hα₀
  ⟨C, hC_pos, fun μ hI hB hα n k hkn U ↦
    (surjLargeDevSum_mixedEntryMatrixPMF_le_spanningLinCombLargeDevSum μ U ε₀).trans
      (hC μ hI hB hα n k hkn)⟩

/-- Fundamental moment inequality when any subset `U : Set (Fin n × Fin k)` of entries of
`iidMatrixPMF n k μ` is replaced by independent uniform random variables, uniformly in `U`. -/
theorem surjLargeDevSum_mixedEntryMatrixPMF_le {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {ε₀ ε' : ℝ} (hε₀ : 0 < ε₀) (hε' : 0 < ε') :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u → ∀ U : Set (Fin n × Fin k),
      surjLargeDevSum (mixedEntryMatrixPMF μ U) M ε₀ ≤ C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ := spanningLinCombLargeDevSum_le (M := M) hI hB u hε₀ hε'
  ⟨C, hC_pos, fun n k hkn U ↦
    (surjLargeDevSum_mixedEntryMatrixPMF_le_spanningLinCombLargeDevSum μ U ε₀).trans (hC n k hkn)⟩

/-- Qualitative exponential decay of `surjLargeDevSum (mixedEntryMatrixPMF μ U) M ε₀`, uniform in
the subset `U` of uniformized entries. -/
theorem exists_theta_lt_one_surjLargeDevSum_mixedEntryMatrixPMF_le {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      ∀ U : Set (Fin n × Fin k), surjLargeDevSum (mixedEntryMatrixPMF μ U) M ε₀ ≤ C * θ ^ n := by
  obtain ⟨ε', hε', hθ_pos, hθ_lt1⟩ := exists_eps_mul_lt_one hI
  obtain ⟨C, hC_pos, hC⟩ := surjLargeDevSum_mixedEntryMatrixPMF_le (M := M) hI hB u hε₀ hε'
  exact ⟨_, C, hθ_pos, hθ_lt1, hC_pos, hC⟩
end LocalRingMomentBounds

end FundamentalMomentInequality

/-! ### 4. $R^\times$-orbit large-deviation bounds on dualizing submodules $\omega_I$ -/

section DualizingOrbitBounds

section ProbOrbitKer
variable {R ω : Type*} [CommRing R] [AddCommGroup ω] [Module R ω] {n k : ℕ}

/-- Probability under `P` that every column of the sampled matrix lies in `q.ker`. -/
noncomputable def probOrbitKer (P : PMF (Matrix (Fin n) (Fin k) R))
    (q : homUnitOrbit R (Fin n → R) ω) : ℝ :=
  ∑' A : {A : Matrix (Fin n) (Fin k) R // ∀ j : Fin k, A.col j ∈ q.ker}, P.toProbDist A.1

lemma probOrbitKer_def (P : PMF (Matrix (Fin n) (Fin k) R)) (q : homUnitOrbit R (Fin n → R) ω) :
    probOrbitKer P q =
      ∑' A : {A : Matrix (Fin n) (Fin k) R // ∀ j : Fin k, A.col j ∈ q.ker}, P.toProbDist A.1 := rfl

/-- `probOrbitKer P q` equals the probability under `P` that `matrixColSpan A ≤ q.ker`. -/
theorem probOrbitKer_eq_tsum_matrixColSpan_le (P : PMF (Matrix (Fin n) (Fin k) R))
    (q : homUnitOrbit R (Fin n → R) ω) :
    probOrbitKer P q =
      ∑' A : {A : Matrix (Fin n) (Fin k) R // matrixColSpan A ≤ q.ker}, P.toProbDist A.1 :=
  (Equiv.subtypeEquivRight fun A ↦ (matrixColSpan_le_iff A q.ker).symm).tsum_eq
    fun A ↦ P.toProbDist A.1

@[simp, grind =]
lemma probOrbitKer_mk (P : PMF (Matrix (Fin n) (Fin k) R)) (χ : (Fin n → R) →ₗ[R] ω) :
    probOrbitKer P (homUnitOrbit.mk χ) = probMatrixKer P χ := rfl

lemma probOrbitKer_nonneg (P : PMF (Matrix (Fin n) (Fin k) R)) (q : homUnitOrbit R (Fin n → R) ω) :
    0 ≤ probOrbitKer P q := by
  induction q using homUnitOrbit.ind with | h χ => exact probMatrixKer_nonneg P χ

lemma probOrbitKer_le_one (P : PMF (Matrix (Fin n) (Fin k) R)) (q : homUnitOrbit R (Fin n → R) ω) :
    probOrbitKer P q ≤ 1 := by
  induction q using homUnitOrbit.ind with | h χ => exact probMatrixKer_le_one P χ
end ProbOrbitKer

/-- Orbit-indexed large-deviation sum over $R^\times$-orbits `q` with `q.range = ω_I`. -/
noncomputable def orbitLargeDevSum {R : Type*} [CommRing R] {n k : ℕ}
    (P : PMF (Matrix (Fin n) (Fin k) R)) (ω : Type*) [AddCommGroup ω] [Module R ω]
    (I : Ideal R) (ε₀ : ℝ) : ℝ :=
  ∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I},
    max (probOrbitKer P q.1 - ((1 + ε₀) / (Nat.card (dualizingSubmodule R ω I) : ℝ)) ^ k) 0

lemma orbitLargeDevSum_def {R : Type*} [CommRing R] {n k : ℕ} (P : PMF (Matrix (Fin n) (Fin k) R))
    (ω : Type*) [AddCommGroup ω] [Module R ω] (I : Ideal R) (ε₀ : ℝ) : orbitLargeDevSum P ω I ε₀ =
      ∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I},
        max (probOrbitKer P q.1 -
          ((1 + ε₀) / (Nat.card (dualizingSubmodule R ω I) : ℝ)) ^ k) 0 := rfl

lemma orbitLargeDevSum_nonneg {R : Type*} [CommRing R] {n k : ℕ}
    (P : PMF (Matrix (Fin n) (Fin k) R)) (ω : Type*) [AddCommGroup ω] [Module R ω] (I : Ideal R)
    (ε₀ : ℝ) : 0 ≤ orbitLargeDevSum P ω I ε₀ := tsum_nonneg fun _ ↦ le_max_right _ _

section CanonicalOrbitBounds
variable {R ω : Type*} [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup ω] [Module R ω]

/-- Over a finite local ring `R` with canonical module `ω`, each $R^\times$-orbit `q` with
`q.range = dualizingSubmodule R ω I` lifts to `|(R / I)ˣ|` surjections `(Fin n → R) →ₗ[R] ω_I`. -/
theorem orbitLargeDevSum_eq_inv_card_units_mul_surjLargeDevSum (hω : Module.IsCanonicalModule R ω)
    {n k : ℕ} (P : PMF (Matrix (Fin n) (Fin k) R)) (I : Ideal R) (ε₀ : ℝ) :
    orbitLargeDevSum P ω I ε₀ =
      (Nat.card (R ⧸ I)ˣ : ℝ)⁻¹ * surjLargeDevSum P (dualizingSubmodule R ω I) ε₀ := by
  classical
  let L := dualizingSubmodule R ω I
  have _ : Finite ω := finite_of_isCanonicalModule hω; have _ : Finite L := inferInstance
  cases nonempty_fintype R; cases nonempty_fintype ω; cases nonempty_fintype L
  have _ : Finite ((Fin n → R) →ₗ[R] L) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite ((Fin n → R) →ₗ[R] ω) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  cases nonempty_fintype ((Fin n → R) →ₗ[R] L); cases nonempty_fintype ((Fin n → R) →ₗ[R] ω)
  cases nonempty_fintype (homUnitOrbit R (Fin n → R) ω)
  let Φ : {f : (Fin n → R) →ₗ[R] L // Function.Surjective f} →
      {q : homUnitOrbit R (Fin n → R) ω // q.range = L} :=
    fun f ↦ ⟨homUnitOrbit.mk (L.subtype ∘ₗ f.1), by
      rw [homUnitOrbit.range_mk, LinearMap.range_comp, LinearMap.range_eq_top.mpr f.2,
        Submodule.map_top, Submodule.range_subtype]⟩
  have hterm (f : {f : (Fin n → R) →ₗ[R] L // Function.Surjective f}) :
      probMatrixKer P f.1 = probOrbitKer P (Φ f).1 :=
    (probMatrixKer_comp_of_injective P f.1 (Submodule.subtype_injective L)).symm
  have hfiber (q : {q : homUnitOrbit R (Fin n → R) ω // q.range = L}) :
      Nat.card {f : {f : (Fin n → R) →ₗ[R] L // Function.Surjective f} // Φ f = q} =
        Nat.card (R ⧸ I)ˣ := by
    let eFib : {f : {f : (Fin n → R) →ₗ[R] L // Function.Surjective f} // Φ f = q} ≃
        {χ : (Fin n → R) →ₗ[R] ω // homUnitOrbit.mk χ = q.1} :=
      { toFun := fun ⟨f, hf⟩ ↦ ⟨L.subtype ∘ₗ f.1, congr_arg Subtype.val hf⟩
        invFun := fun ⟨χ, hχ⟩ ↦
          have hr : LinearMap.range χ = L :=
            (homUnitOrbit.range_mk χ).symm.trans ((congr_arg homUnitOrbit.range hχ).trans q.2)
          let f₀ : (Fin n → R) →ₗ[R] L := χ.codRestrict L fun v ↦ hr ▸ LinearMap.mem_range_self χ v
          ⟨⟨f₀, fun y ↦ let ⟨v, hv⟩ := (hr.symm ▸ y.2 : (y : ω) ∈ LinearMap.range χ)
            ⟨v, Subtype.ext hv⟩⟩, Subtype.ext (by
              dsimp only [Φ]; rw [show L.subtype ∘ₗ f₀ = χ by ext v; rfl, hχ])⟩
        left_inv := fun _ ↦ Subtype.ext <| Subtype.ext <| LinearMap.ext fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }
    rw [Nat.card_congr eFib, natCard_homUnitOrbit_fiber hω q.1, homUnitOrbit.annIdeal_def, q.2,
      annihilator_dualizingSubmodule hω I]
  let g (q : {q : homUnitOrbit R (Fin n → R) ω // q.range = L}) : ℝ :=
    max (probOrbitKer P q.1 - ((1 + ε₀) / (Nat.card L : ℝ)) ^ k) 0
  have hsum : surjLargeDevSum P L ε₀ = (Nat.card (R ⧸ I)ˣ : ℝ) * orbitLargeDevSum P ω I ε₀ := by
    rw [surjLargeDevSum_def, orbitLargeDevSum_def, tsum_fintype, tsum_fintype]; simp_rw [hterm]
    change (∑ f : {f : (Fin n → R) →ₗ[R] L // Function.Surjective f}, g (Φ f)) =
      (Nat.card (R ⧸ I)ˣ : ℝ) * ∑ q : {q : homUnitOrbit R (Fin n → R) ω // q.range = L}, g q
    rw [← (Equiv.sigmaFiberEquiv Φ).sum_comp (fun f ↦ g (Φ f)), Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ congr_arg g x.2, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hfiber q, nsmul_eq_mul]
  have _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

/-- Upper bound `orbitLargeDevSum P ω I ε₀ ≤ surjLargeDevSum P (dualizingSubmodule R ω I) ε₀`. -/
theorem orbitLargeDevSum_le_surjLargeDevSum (hω : Module.IsCanonicalModule R ω) {n k : ℕ}
    (P : PMF (Matrix (Fin n) (Fin k) R)) (I : Ideal R) (ε₀ : ℝ) :
    orbitLargeDevSum P ω I ε₀ ≤ surjLargeDevSum P (dualizingSubmodule R ω I) ε₀ := by
  rw [orbitLargeDevSum_eq_inv_card_units_mul_surjLargeDevSum hω P I ε₀]
  have _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.card_pos))
    (surjLargeDevSum_nonneg P _ ε₀)).trans_eq (one_mul _)

/-- Uniform-in-`minNonzeroEntryProb` bound on `orbitLargeDevSum` for `iidMatrixPMF n k μ`. -/
theorem orbitLargeDevSum_iidMatrixPMF_le_of_minNonzeroEntryProb
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) (u : ℤ) {ε₀ ε' α₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε' : 0 < ε') (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroEntryProb μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      orbitLargeDevSum (iidMatrixPMF n k μ) ω I ε₀ ≤ C * ((1 - betaParam R μ) * (1 + ε')) ^ n := by
  have _ : Finite ω := finite_of_isCanonicalModule hω
  obtain ⟨C, hC_pos, hC⟩ := surjLargeDevSum_iidMatrixPMF_le_of_minNonzeroModProb (R := R)
    (M := dualizingSubmodule R ω I) u hε₀ hε' hα₀
  exact ⟨C, hC_pos, fun μ hI hB hα n k hkn ↦ (orbitLargeDevSum_le_surjLargeDevSum hω _ I ε₀).trans
    (hC μ hI hB (hα.trans (minNonzeroEntryProb_le_minNonzeroModProb μ)) n k hkn)⟩

/-- Quantitative fundamental moment inequality for `orbitLargeDevSum` on `iidMatrixPMF n k μ`. -/
theorem orbitLargeDevSum_iidMatrixPMF_le (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {ε₀ ε' : ℝ} (hε₀ : 0 < ε₀) (hε' : 0 < ε') :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      orbitLargeDevSum (iidMatrixPMF n k μ) ω I ε₀ ≤ C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ := orbitLargeDevSum_iidMatrixPMF_le_of_minNonzeroEntryProb hω I u hε₀ hε'
    (minNonzeroEntryProb_pos μ)
  ⟨C, hC_pos, fun n k hkn ↦ hC μ hI hB le_rfl n k hkn⟩

/-- Uniform-in-`minNonzeroEntryProb` bound on `orbitLargeDevSum` for `mixedEntryMatrixPMF μ U`. -/
theorem orbitLargeDevSum_mixedEntryMatrixPMF_le_of_minNonzeroEntryProb
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) (u : ℤ) {ε₀ ε' α₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε' : 0 < ε') (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroEntryProb μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      ∀ U : Set (Fin n × Fin k), orbitLargeDevSum (mixedEntryMatrixPMF μ U) ω I ε₀ ≤
        C * ((1 - betaParam R μ) * (1 + ε')) ^ n := by
  have _ : Finite ω := finite_of_isCanonicalModule hω
  obtain ⟨C, hC_pos, hC⟩ := surjLargeDevSum_mixedEntryMatrixPMF_le_of_minNonzeroModProb (R := R)
    (M := dualizingSubmodule R ω I) u hε₀ hε' hα₀
  exact ⟨C, hC_pos, fun μ hI hB hα n k hkn U ↦ (orbitLargeDevSum_le_surjLargeDevSum hω _ I ε₀).trans
    (hC μ hI hB (hα.trans (minNonzeroEntryProb_le_minNonzeroModProb μ)) n k hkn U)⟩

/-- Quantitative fundamental moment inequality for `orbitLargeDevSum` when any subset `U` of
matrix entries is replaced by independent uniform random variables on `R`. -/
theorem orbitLargeDevSum_mixedEntryMatrixPMF_le (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {ε₀ ε' : ℝ} (hε₀ : 0 < ε₀) (hε' : 0 < ε') :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u → ∀ U : Set (Fin n × Fin k),
      orbitLargeDevSum (mixedEntryMatrixPMF μ U) ω I ε₀ ≤
        C * ((1 - betaParam R μ) * (1 + ε')) ^ n :=
  let ⟨C, hC_pos, hC⟩ := orbitLargeDevSum_mixedEntryMatrixPMF_le_of_minNonzeroEntryProb hω I u
    hε₀ hε' (minNonzeroEntryProb_pos μ)
  ⟨C, hC_pos, fun n k hkn U ↦ hC μ hI hB le_rfl n k hkn U⟩
end CanonicalOrbitBounds

end DualizingOrbitBounds

end Papers.arxiv_2601_10821
