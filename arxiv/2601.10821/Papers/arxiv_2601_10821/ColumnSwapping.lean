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

public import Papers.arxiv_2601_10821.DualizingFourier
public import Papers.arxiv_2601_10821.MomentInequality
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.MatlisDuality.FiniteLength

/-!
# The Column-Swapping Estimate and Its Consequences

Formalizes `Main_File.tex` §2.1–§2.3 (lines 307–1274): appending a column vector `[M | v]`, right
$SL_{m+1}(R)$ invariance and coset randomization (`eqn:totalvariationdistance`, `eqn:projMuv`),
Fourier orbit reduction (`lem:firstreduction`), the per-ideal orbit estimate (`eqn:chisumomegai`),
the central inequality (`lem:centralinequality`, repaired with an explicit `signedL1Norm ν` factor
and proved sharp by `counterexample_centralinequality_unscaled`), the quantitative and qualitative
column-swapping estimates (`thm:quantheorem`, `thm:qualtheorem`, uniformly for mixed uniform/i.i.d.
entries), and the upper-unitriangular double-coset quotient $T_k \backslash \mathrm{Mat}_{k,l}/T_l$
corollary (`Main_File.tex`, lines 724–729).

## Main declarations

- `appendCol`, `pmfAppendCol`: appended-column matrix $[M \mid v]$ and independent matrix-column
  distribution.
- `pmfAppendCol_map_eq_cosetRandomized`, `pmfTvDist_pmfAppendCol_map_le`: coset-randomization
  identity and TV bound for any right $SL_{m+1}(R)$-invariant map (or any map invariant under
  adding column-span vectors to the last column).
- `sum_cosetAvgProj_l1_le_orbit`, `sum_cosetAvgProj_l1_le_orbit_nonzero`: Fourier-orbit reduction
  (`lem:firstreduction`).
- `sum_surj_orbit_l1_mul_probOrbitKer_le_of_minNonzeroEntryProb`,
  `centralInequality_signed_of_minNonzeroEntryProb`,
  `centralInequality_sub_uniform_of_minNonzeroEntryProb`: repaired arbitrary-`ν` and sharp
  `P₁ - Unif` central inequalities (`eqn:chisumomegai`, `lem:centralinequality`), together with
  `counterexample_centralinequality_unscaled`.
- `maxL2LinfBound`, `maxL2LinfBound_lt_one`, `columnSwapping_quant_mixed_of_minNonzeroEntryProb`,
  `columnSwapping_quant_mixed`, `columnSwapping_quant`, `columnSwapping_qual_mixed`,
  `columnSwapping_qual`: quantitative and qualitative column-swapping estimates (`thm:quantheorem`,
  `thm:qualtheorem`).
- `UnitUpperTriDoubleCoset`, `unitUpperTriDoubleCosetMk`,
  `pmfTvDist_unitUpperTriDoubleCoset_appendCol_le`: upper-unitriangular double-coset quotient and
  column-swapping corollary.

## Source correspondence

- `Main_File.tex` (§2.1–§2.3, lines 307–1274):
  - `eqn:totalvariationdistance`, `eqn:projMuv`: `pmfAppendCol_map_eq_cosetRandomized`,
    `pmfTvDist_pmfAppendCol_map_le`.
  - `lem:firstreduction` (`eqn:firstreduction`): `sum_cosetAvgProj_l1_le_orbit`,
    `sum_cosetAvgProj_l1_le_orbit_nonzero`.
  - `eqn:chisumomegai`, `lem:centralinequality` (`eqn:centralinequality`):
    `sum_surj_orbit_l1_mul_probOrbitKer_le_of_minNonzeroEntryProb`,
    `centralInequality_signed_of_minNonzeroEntryProb`,
    `centralInequality_sub_uniform_of_minNonzeroEntryProb`,
    `counterexample_centralinequality_unscaled`.
  - `thm:quantheorem` (`eqn:thetaequation`), `thm:qualtheorem` (`eqn:lrtinequality`):
    `maxL2LinfBound`, `maxL2LinfBound_lt_one`, `columnSwapping_quant_mixed_of_minNonzeroEntryProb`,
    `columnSwapping_quant_mixed`, `columnSwapping_quant`, `columnSwapping_qual_mixed`,
    `columnSwapping_qual`.
  - Upper-triangular double-quotient corollary (lines 716–729): `UnitUpperTriDoubleCoset`,
    `unitUpperTriDoubleCosetMk`, `pmfTvDist_unitUpperTriDoubleCoset_appendCol_le`.

## Formalization notes

- `Main_File.tex` (`lem:centralinequality`, lines 861–900, and `eqn:chisumomegai`, lines 1147–1207):
  for an arbitrary signed measure $\nu$, the second term requires a factor of $\|\nu\|_1$ (without
  it, `counterexample_centralinequality_unscaled` refutes the unscaled bound on $R = \mathbb{Z}/2$
  with $\mathrm{Bernoulli}(1/4)$ entries). For $\nu = \nu_1 - \nu_0$ with $\nu_0$ uniform, the
  unscaled bound holds verbatim (`centralInequality_sub_uniform_of_minNonzeroEntryProb`).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2601_10821

/-! ### 1. Appended-column matrix, `SL` invariance, and coset randomization (§2.1–§2.2) -/

section AppendCol

/-- Append a column vector `v : Fin n → R` to the right of `M : Matrix (Fin n) (Fin m) R`,
forming the $n \times (m + 1)$ matrix $[M \mid v]$. -/
def appendCol {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) :
    Matrix (Fin n) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j₀ ↦ M i j₀) j

lemma appendCol_def {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) :
    appendCol M v = Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j₀ ↦ M i j₀) j := rfl

@[simp, grind =]
lemma appendCol_castSucc {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R)
    (i : Fin n) (j : Fin m) : appendCol M v i j.castSucc = M i j := by simp [appendCol_def]

@[simp, grind =]
lemma appendCol_last {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R)
    (i : Fin n) : appendCol M v i (Fin.last m) = v i := by simp [appendCol_def]

/-- Distribution of $[M \mid v]$ for independent $M \sim P$ and $v \sim V$. -/
noncomputable def pmfAppendCol {R : Type*} {n m : ℕ}
    (P : PMF (Matrix (Fin n) (Fin m) R)) (V : PMF (Fin n → R)) :
    PMF (Matrix (Fin n) (Fin (m + 1)) R) :=
  P.bind fun M ↦ V.map fun v ↦ appendCol M v

lemma pmfAppendCol_def {R : Type*} {n m : ℕ}
    (P : PMF (Matrix (Fin n) (Fin m) R)) (V : PMF (Fin n → R)) :
    pmfAppendCol P V = P.bind fun M ↦ V.map fun v ↦ appendCol M v := rfl

private def appendColEquiv {R : Type*} (n m : ℕ) :
    (Matrix (Fin n) (Fin m) R × (Fin n → R)) ≃ Matrix (Fin n) (Fin (m + 1)) R where
  toFun p := appendCol p.1 p.2
  invFun A := (Matrix.of fun i j ↦ A i j.castSucc, fun i ↦ A i (Fin.last m))
  left_inv p := Prod.ext (by ext i j; simp) (by ext i; simp)
  right_inv A := by ext i j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp

/-- Pointwise evaluation of `pmfAppendCol` on an $n \times (m + 1)$ matrix. -/
theorem pmfAppendCol_apply {R : Type*} {n m : ℕ}
    (P : PMF (Matrix (Fin n) (Fin m) R)) (V : PMF (Fin n → R))
    (A : Matrix (Fin n) (Fin (m + 1)) R) :
    pmfAppendCol P V A =
      P (Matrix.of fun i j ↦ A i j.castSucc) * V (fun i ↦ A i (Fin.last m)) := by
  classical
  rw [pmfAppendCol_def, PMF.bind_apply]; simp_rw [PMF.map_apply]
  let M₀ : Matrix (Fin n) (Fin m) R := Matrix.of fun i j ↦ A i j.castSucc
  let v₀ : Fin n → R := fun i ↦ A i (Fin.last m)
  have hiff : ∀ M v, A = appendCol M v ↔ M = M₀ ∧ v = v₀ := fun M v ↦ by
    have h := (appendColEquiv (R := R) n m).eq_symm_apply (x := A) (y := (M, v))
    exact ⟨fun hA ↦ let hp := h.mpr hA.symm; ⟨congr_arg Prod.fst hp, congr_arg Prod.snd hp⟩,
      fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ((appendColEquiv (R := R) n m).apply_symm_apply A).symm⟩
  rw [tsum_eq_single M₀]
  · congr 1; rw [tsum_eq_single v₀]
    · simp [(hiff M₀ v₀).mpr ⟨rfl, rfl⟩]
    · intro v hv; simp [hiff, hv]
  · intro M hM; simp [hiff, hM]

/-- Appending an independent i.i.d. column to an i.i.d. matrix yields an i.i.d. matrix. -/
theorem pmfAppendCol_iidMatrixPMF {R : Type*} (n m : ℕ) (μ : PMF R) :
    pmfAppendCol (iidMatrixPMF n m μ) (iidVecPMF n μ) = iidMatrixPMF n (m + 1) μ := by
  ext A
  rw [pmfAppendCol_apply, iidMatrixPMF_apply, iidVecPMF_apply, iidMatrixPMF_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [Fin.prod_univ_castSucc]; simp

/-- The uniform distribution on `Fin n → R` equals `iidVecPMF n (uniformOfFinite R)`. -/
theorem uniformOfFinite_pi_eq_iidVecPMF (R : Type*) [Nonempty R] [Finite R] (n : ℕ) :
    uniformOfFinite (Fin n → R) = iidVecPMF n (uniformOfFinite R) := by
  ext v; rw [iidVecPMF_apply]
  simp only [uniformOfFinite_apply, Nat.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]

/-- Appending an independent uniform column to a uniform matrix yields a uniform matrix. -/
theorem pmfAppendCol_haarMatrixPMF (R : Type*) [Nonempty R] [Finite R] (n m : ℕ) :
    pmfAppendCol (haarMatrixPMF R n m) (uniformOfFinite (Fin n → R)) =
      haarMatrixPMF R n (m + 1) := by
  rw [haarMatrixPMF_def, haarMatrixPMF_def, uniformOfFinite_pi_eq_iidVecPMF,
    pmfAppendCol_iidMatrixPMF]

private def lastColShearMatrix {R : Type*} [CommRing R] {m : ℕ} (c : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun a b ↦ if a = b then 1 else if b = Fin.last m then Fin.lastCases 0 c a else 0

private lemma lastColShearMatrix_isUpperUnitriangular {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) : (lastColShearMatrix c).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]; refine ⟨?_, fun i ↦ by simp [lastColShearMatrix]⟩
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  have hnotlast : j ≠ Fin.last m := fun h ↦ by subst h; exact not_lt.mpr (Fin.le_last i) hij
  simp [lastColShearMatrix, hne, hnotlast]

private lemma appendCol_mul_lastColShearMatrix {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) (c : Fin m → R) :
    appendCol M v * lastColShearMatrix c = appendCol M (v + M *ᵥ c) := by
  ext i j; rw [Matrix.mul_apply]
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · rw [appendCol_last, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hlast : appendCol M v i (Fin.last m) * lastColShearMatrix c (Fin.last m) (Fin.last m) =
        v i := by simp [lastColShearMatrix]
    rw [hlast, add_comm]; congr 1
    refine Finset.sum_congr rfl fun j₀ _ ↦ by simp [lastColShearMatrix, Fin.castSucc_ne_last j₀]
  · rw [appendCol_castSucc, Finset.sum_eq_single j₀.castSucc]
    · simp [lastColShearMatrix]
    · intro k _ hk; simp [lastColShearMatrix, hk, Fin.castSucc_ne_last j₀]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Adding a linear combination of the columns of `M` to the appended column `v` is realized by
right multiplication by an upper-unitriangular matrix in $SL_{m+1}(R)$. -/
theorem appendCol_add_mulVec_eq_mul_sl {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) (c : Fin m → R) :
    ∃ s : Matrix.SpecialLinearGroup (Fin (m + 1)) R,
      appendCol M (v + M *ᵥ c) = appendCol M v * (s : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :=
  ⟨⟨lastColShearMatrix c, (lastColShearMatrix_isUpperUnitriangular c).det_eq_one⟩,
    (appendCol_mul_lastColShearMatrix M v c).symm⟩

/-- Any right $SL_{m+1}(R)$-invariant map on $n \times (m + 1)$ matrices is invariant under adding
an element of `matrixColSpan M` to the last column of `appendCol M v`. -/
theorem invariant_appendCol_add_of_right_sl_invariant {R α : Type*} [CommRing R] {n m : ℕ}
    {F : Matrix (Fin n) (Fin (m + 1)) R → α}
    (hF : ∀ A (s : Matrix.SpecialLinearGroup (Fin (m + 1)) R),
      F (A * (s : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) = F A)
    (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) {b : Fin n → R} (hb : b ∈ matrixColSpan M) :
    F (appendCol M (v + b)) = F (appendCol M v) := by
  obtain ⟨c, rfl⟩ := (mem_matrixColSpan_iff M b).mp hb
  obtain ⟨s, hs⟩ := appendCol_add_mulVec_eq_mul_sl M v c; rw [hs, hF]

private lemma pmf_map_const_eq_pure' {X Y : Type*} (p : PMF X) (y : Y) :
    p.map (fun _ ↦ y) = PMF.pure y := by
  classical
  ext z; rw [PMF.map_apply, PMF.pure_apply]; by_cases hz : z = y <;> simp [hz]

/-- Coset-randomization identity (`eqn:totalvariationdistance`, `Main_File.tex` lines 388–408):
if `F` is invariant under adding elements of `matrixColSpan M` to the appended column, then
pushing forward `[M | v]` along `F` agrees with pushing forward `[M | v + Unif(im M)]`. -/
theorem pmfAppendCol_map_eq_cosetRandomized {R α : Type*} [CommRing R] [Finite R] {n m : ℕ}
    (P : PMF (Matrix (Fin n) (Fin m) R)) (V : PMF (Fin n → R))
    {F : Matrix (Fin n) (Fin (m + 1)) R → α}
    (hF : ∀ M v (b : matrixColSpan M), F (appendCol M (v + b.1)) = F (appendCol M v)) :
    (pmfAppendCol P V).map F =
      (P.bind fun M ↦ (pmfAddUniformSubmodule (matrixColSpan M) V).map (appendCol M)).map F := by
  rw [pmfAppendCol_def, PMF.map_bind, PMF.map_bind]
  refine congr_arg P.bind (funext fun M ↦ ?_)
  rw [PMF.map_comp, PMF.map_comp, pmfAddUniformSubmodule_def, PMF.map_bind]
  symm; rw [← PMF.bind_pure_comp (F ∘ appendCol M) V]
  refine congr_arg V.bind (funext fun v ↦ ?_)
  rw [PMF.map_comp, show (F ∘ appendCol M) ∘ (fun b : matrixColSpan M ↦ v + b.1) =
    fun _ ↦ F (appendCol M v) from funext fun b ↦ hF M v b]
  exact pmf_map_const_eq_pure' _ (F (appendCol M v))

/-- Total variation distance between two mixtures `P.bind K₁` and `P.bind K₀` is bounded by the
`P`-average of pointwise TV distances. -/
theorem pmfTvDist_bind_le {X Y : Type*} [Finite X] [Finite Y] (P : PMF X) (K₁ K₀ : X → PMF Y) :
    pmfTvDist (P.bind K₁) (P.bind K₀) ≤ ∑' x : X, P.toProbDist x * pmfTvDist (K₁ x) (K₀ x) := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  have hsub : ∀ y : Y, (P.bind K₁).toProbDist y - (P.bind K₀).toProbDist y =
      ∑ x : X, P.toProbDist x * ((K₁ x).toProbDist y - (K₀ x).toProbDist y) := fun y ↦ by
    have hK (K : X → PMF Y) :
        (P.bind K).toProbDist y = ∑ x : X, P.toProbDist x * (K x).toProbDist y := by
      rw [PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun x _ ↦ by
          rw [ENNReal.toReal_mul, PMF.toProbDist_apply, PMF.toProbDist_apply]
      · exact fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top P x) (PMF.apply_ne_top (K x) y)
    rw [hK K₁, hK K₀, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (mul_sub _ _ _).symm
  rw [pmfTvDist_apply, tsum_fintype, tsum_fintype]
  calc
    ∑ y : Y, |(P.bind K₁).toProbDist y - (P.bind K₀).toProbDist y|
        ≤ ∑ y : Y, ∑ x : X, |P.toProbDist x * ((K₁ x).toProbDist y - (K₀ x).toProbDist y)| := by
          simp_rw [hsub]; exact Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, P.toProbDist x * pmfTvDist (K₁ x) (K₀ x) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [pmfTvDist_apply, tsum_fintype, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (PMF.toProbDist_nonneg P x)]

/-- Column-swapping TV reduction (`eqn:projMuv`, `Main_File.tex` lines 409–425): for any map `F`
invariant under adding `matrixColSpan M` vectors to the last column of `[M | v]`, the TV distance
between `F [M | v₁]` and `F [M | v₀]` is bounded by the `P`-average of coset-averaged distances. -/
theorem pmfTvDist_pmfAppendCol_map_le {R α : Type*} [CommRing R] [Finite R] {n m : ℕ}
    (P : PMF (Matrix (Fin n) (Fin m) R)) (V₁ V₀ : PMF (Fin n → R))
    {F : Matrix (Fin n) (Fin (m + 1)) R → α}
    (hF : ∀ M v (b : matrixColSpan M), F (appendCol M (v + b.1)) = F (appendCol M v)) :
    pmfTvDist ((pmfAppendCol P V₁).map F) ((pmfAppendCol P V₀).map F) ≤
      ∑' M : Matrix (Fin n) (Fin m) R,
        P.toProbDist M *
          pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) V₁)
            (pmfAddUniformSubmodule (matrixColSpan M) V₀) := by
  rw [pmfAppendCol_map_eq_cosetRandomized P V₁ hF, pmfAppendCol_map_eq_cosetRandomized P V₀ hF]
  refine (pmfTvDist_map_le F _ _).trans ((pmfTvDist_bind_le P _ _).trans ?_)
  cases nonempty_fintype R; rw [tsum_fintype, tsum_fintype]
  exact Finset.sum_le_sum fun M _ ↦
    mul_le_mul_of_nonneg_left (pmfTvDist_map_le (appendCol M) _ _) (PMF.toProbDist_nonneg P M)

/-- Specialization of `pmfTvDist_pmfAppendCol_map_le` to any right $SL_{m+1}(R)$-invariant map. -/
theorem pmfTvDist_pmfAppendCol_map_le_of_sl {R α : Type*} [CommRing R] [Finite R] {n m : ℕ}
    (P : PMF (Matrix (Fin n) (Fin m) R)) (V₁ V₀ : PMF (Fin n → R))
    {F : Matrix (Fin n) (Fin (m + 1)) R → α}
    (hF : ∀ A (s : Matrix.SpecialLinearGroup (Fin (m + 1)) R),
      F (A * (s : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) = F A) :
    pmfTvDist ((pmfAppendCol P V₁).map F) ((pmfAppendCol P V₀).map F) ≤
      ∑' M : Matrix (Fin n) (Fin m) R,
        P.toProbDist M *
          pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) V₁)
            (pmfAddUniformSubmodule (matrixColSpan M) V₀) :=
  pmfTvDist_pmfAppendCol_map_le P V₁ V₀ fun M v b ↦
    invariant_appendCol_add_of_right_sl_invariant hF M v b.2

end AppendCol

/-! ### 2. Fourier-orbit reduction (`lem:firstreduction`, §2.3) -/

section FirstReduction

variable {R ω : Type*} [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup ω] [Module R ω]

/-- Full-orbit form of `lem:firstreduction` (`Main_File.tex` lines 1035–1121): for any signed
measure $\nu$ on $R^n$ and distribution $P$ on $\mathrm{Mat}_{n,k}(R)$,
$\sum_M P(M) \|\mathrm{proj}_{\mathrm{im}(M)} \nu\|_1 \le
\sum_q \|\nu_q\|_1 \mathbb{P}(\mathrm{im}(M) \le \ker q)$. -/
theorem sum_cosetAvgProj_l1_le_orbit (hω : Module.IsCanonicalModule R ω) {n k : ℕ}
    (P : PMF (Matrix (Fin n) (Fin k) R)) (ν : (Fin n → R) → ℝ) :
    (∑' M : Matrix (Fin n) (Fin k) R,
        P.toProbDist M * signedL1Norm (cosetAvgProj (matrixColSpan M) ν)) ≤
      ∑' q : homUnitOrbit R (Fin n → R) ω,
        signedL1Norm (fourierOrbitProj R (Fin n → R) ω q ν) * probOrbitKer P q := by
  classical
  have _ : Finite ω := finite_of_isCanonicalModule hω
  cases nonempty_fintype R; cases nonempty_fintype (homUnitOrbit R (Fin n → R) ω)
  rw [tsum_fintype, tsum_fintype]
  have hpoint : ∀ M : Matrix (Fin n) (Fin k) R,
      signedL1Norm (cosetAvgProj (matrixColSpan M) ν) ≤
        ∑ q : homUnitOrbit R (Fin n → R) ω,
          if matrixColSpan M ≤ q.ker then signedL1Norm (fourierOrbitProj R (Fin n → R) ω q ν)
          else 0 := fun M ↦ by
    rw [cosetAvgProj_eq_sum_fourierOrbitProj hω (matrixColSpan M) ν, ← Finset.sum_filter]
    exact signedL1Norm_sum_le _ _
  calc
    ∑ M : Matrix (Fin n) (Fin k) R,
        P.toProbDist M * signedL1Norm (cosetAvgProj (matrixColSpan M) ν)
        ≤ ∑ M : Matrix (Fin n) (Fin k) R, P.toProbDist M *
            ∑ q : homUnitOrbit R (Fin n → R) ω,
              if matrixColSpan M ≤ q.ker then signedL1Norm (fourierOrbitProj R (Fin n → R) ω q ν)
              else 0 := Finset.sum_le_sum fun M _ ↦
            mul_le_mul_of_nonneg_left (hpoint M) (PMF.toProbDist_nonneg P M)
    _ = ∑ q : homUnitOrbit R (Fin n → R) ω, ∑ M : Matrix (Fin n) (Fin k) R,
          if matrixColSpan M ≤ q.ker then
            P.toProbDist M * signedL1Norm (fourierOrbitProj R (Fin n → R) ω q ν)
          else 0 := by simp_rw [Finset.mul_sum, mul_ite, mul_zero]; exact Finset.sum_comm
    _ = ∑ q : homUnitOrbit R (Fin n → R) ω,
          signedL1Norm (fourierOrbitProj R (Fin n → R) ω q ν) * probOrbitKer P q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [probOrbitKer_eq_tsum_matrixColSpan_le, tsum_fintype, ← Finset.sum_filter,
            Finset.mul_sum]
          rw [Finset.sum_subtype (Finset.univ.filter fun M : Matrix (Fin n) (Fin k) R ↦
              matrixColSpan M ≤ q.ker)
              (p := fun M : Matrix (Fin n) (Fin k) R ↦ matrixColSpan M ≤ q.ker) (by simp)
              (fun M ↦ P.toProbDist M * signedL1Norm (fourierOrbitProj R (Fin n → R) ω q ν))]
          exact Finset.sum_congr rfl fun M _ ↦ mul_comm _ _

/-- **Sublemma `lem:firstreduction`** (`Main_File.tex`, `eqn:firstreduction`, lines 1006–1033):
when `signedTotalMass ν = 0` (in particular for `ν = ν₁ - ν₀`), the trivial orbit `q = [0]` drops
out of the Fourier-orbit upper bound. -/
theorem sum_cosetAvgProj_l1_le_orbit_nonzero (hω : Module.IsCanonicalModule R ω) {n k : ℕ}
    (P : PMF (Matrix (Fin n) (Fin k) R)) {ν : (Fin n → R) → ℝ} (hν : signedTotalMass ν = 0) :
    (∑' M : Matrix (Fin n) (Fin k) R,
        P.toProbDist M * signedL1Norm (cosetAvgProj (matrixColSpan M) ν)) ≤
      ∑' q : {q : homUnitOrbit R (Fin n → R) ω // q ≠ homUnitOrbit.mk 0},
        signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) * probOrbitKer P q.1 := by
  classical
  have _ : Finite ω := finite_of_isCanonicalModule hω
  cases nonempty_fintype R; cases nonempty_fintype (homUnitOrbit R (Fin n → R) ω)
  refine (sum_cosetAvgProj_l1_le_orbit hω P ν).trans_eq ?_
  rw [tsum_fintype, tsum_fintype]
  let q₀ : homUnitOrbit R (Fin n → R) ω := homUnitOrbit.mk 0
  have hzero : signedL1Norm (fourierOrbitProj R (Fin n → R) ω q₀ ν) * probOrbitKer P q₀ = 0 := by
    rw [show q₀ = homUnitOrbit.mk 0 from rfl,
      fourierOrbitProj_zero_of_signedTotalMass_eq_zero hν, signedL1Norm_zero, zero_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀), hzero, zero_add]
  exact Finset.sum_subtype (Finset.univ.erase q₀) (p := fun q ↦ q ≠ q₀) (by simp)
    (fun q ↦ signedL1Norm (fourierOrbitProj R (Fin n → R) ω q ν) * probOrbitKer P q)

/-- For every nonzero orbit `q ≠ [0]`, the uniform distribution on $R^n$ has zero Fourier-orbit
projection. -/
theorem fourierOrbitProj_uniformOfFinite_eq_zero {n : ℕ} {q : homUnitOrbit R (Fin n → R) ω}
    (hq : q ≠ homUnitOrbit.mk 0) (hω : Module.IsCanonicalModule R ω) :
    fourierOrbitProj R (Fin n → R) ω q (uniformOfFinite (Fin n → R)).toProbDist = 0 := by
  have htop_mem : (uniformOfFinite (Fin n → R)).toProbDist ∈
      fourierComponentSubspace R (⊤ : Submodule R (Fin n → R)) := by
    rw [fourierComponentSubspace_top]; intro x y; simp
  have hne : (⊤ : Submodule R (Fin n → R)) ≠ q.ker := fun h ↦ hq <|
    homUnitOrbit.ker_injective hω (by rw [homUnitOrbit.ker_mk, LinearMap.ker_zero, h])
  rw [fourierOrbitProj_def]; exact fourierComponentProj_of_mem_ne hne htop_mem

end FirstReduction

/-! ### 3. Per-ideal orbit estimate (`eqn:chisumomegai`) and central inequality (§2.3) -/

section CentralInequality

private lemma pi_mod_ideal_linearEquiv {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Nonempty (((Fin n → R) ⧸ (I • (⊤ : Submodule R (Fin n → R)))) ≃ₗ[R] (Fin n → R ⧸ I)) := by
  let f : (Fin n → R) →ₗ[R] (Fin n → R ⧸ I) :=
    { toFun := fun v i ↦ Ideal.Quotient.mk I (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add _ _ _
      map_smul' := fun r v ↦ funext fun i ↦ by simp [Algebra.smul_def] }
  have hsurj : Function.Surjective f := fun w ↦ by
    choose g hg using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (w i)
    exact ⟨g, funext hg⟩
  have hker : LinearMap.ker f = I • (⊤ : Submodule R (Fin n → R)) := by
    ext v; constructor
    · intro hv
      exact smul_single_mem_ideal_smul_top v fun i ↦
        (Ideal.Quotient.eq_zero_iff_mem).mp (congr_fun hv i)
    · intro hv
      have hle : I • (⊤ : Submodule R (Fin n → R)) ≤ LinearMap.ker f := by
        rw [Submodule.smul_le]; intro r hr w _; ext i
        change Ideal.Quotient.mk I (r * w i) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]; exact I.mul_mem_right (w i) hr
      exact hle hv
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)⟩

private lemma natCard_pi_mod_ideal {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Nat.card ((Fin n → R) ⧸ (I • (⊤ : Submodule R (Fin n → R)))) = Nat.card (R ⧸ I) ^ n := by
  obtain ⟨e⟩ := pi_mod_ideal_linearEquiv I n
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

section FixedCanonical
variable {R ω : Type*} [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup ω] [Module R ω]

private lemma sum_surj_orbit_split (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    {n k : ℕ} {u : ℤ} (hkn : (k : ℤ) = (n : ℤ) + u)
    (P : PMF (Matrix (Fin n) (Fin k) R)) (ν : (Fin n → R) → ℝ)
    {B ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I},
      signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) ≤
        B * Real.sqrt (Nat.card (dualizingSubmodule R ω I) : ℝ)) :
    (∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I},
        signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) * probOrbitKer P q.1) ≤
      B * Real.sqrt (Nat.card (dualizingSubmodule R ω I) : ℝ) * orbitLargeDevSum P ω I ε₀ +
        ((1 + ε₀) / (Nat.card (dualizingSubmodule R ω I) : ℝ)) ^ u * (1 + ε₀) ^ n *
          signedL2Norm (signedModIdeal I ν) := by
  classical
  have _ : Finite ω := finite_of_isCanonicalModule hω
  cases nonempty_fintype R; cases nonempty_fintype (homUnitOrbit R (Fin n → R) ω)
  let L := dualizingSubmodule R ω I
  let c : ℝ := (1 + ε₀) / (Nat.card L : ℝ)
  have hcardL_eq : Nat.card L = Nat.card (R ⧸ I) := natCard_dualizingSubmodule hω I
  have _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hcardL_pos : (0 : ℝ) < (Nat.card L : ℝ) := by
    rw [hcardL_eq]; exact Nat.cast_pos.mpr Nat.card_pos
  have hc_pos : 0 < c := div_pos (by linarith) hcardL_pos
  rw [tsum_fintype, orbitLargeDevSum_def, tsum_fintype, Finset.mul_sum]
  have hterm : ∀ q : {q : homUnitOrbit R (Fin n → R) ω // q.range = L},
      signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) * probOrbitKer P q.1 ≤
        B * Real.sqrt (Nat.card L : ℝ) * max (probOrbitKer P q.1 - c ^ k) 0 +
          c ^ k * signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) := fun q ↦ by
    have hp : probOrbitKer P q.1 ≤ max (probOrbitKer P q.1 - c ^ k) 0 + c ^ k := by
      linarith [le_max_left (probOrbitKer P q.1 - c ^ k) 0]
    have h1 := mul_le_mul_of_nonneg_left hp
      (signedL1Norm_nonneg (fourierOrbitProj R (Fin n → R) ω q.1 ν))
    rw [mul_add] at h1
    have h2 := mul_le_mul_of_nonneg_right (hB q) (le_max_right (probOrbitKer P q.1 - c ^ k) 0)
    linarith [mul_comm (signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν)) (c ^ k)]
  refine (Finset.sum_le_sum fun q _ ↦ hterm q).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; gcongr
  have hfourier := sum_surj_orbit_signedL1Norm_le (M := Fin n → R) hω I ν
  have hmod_card : (Nat.card ((Fin n → R) ⧸ (I • (⊤ : Submodule R (Fin n → R)))) : ℝ) =
      (Nat.card L : ℝ) ^ n := by rw [natCard_pi_mod_ideal, hcardL_eq, Nat.cast_pow]
  have hsum_le : (∑ q : {q : homUnitOrbit R (Fin n → R) ω // q.range = L},
        signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν)) ≤
      (Nat.card L : ℝ) ^ n * signedL2Norm (signedModIdeal I ν) := by
    have h1 : (1 : ℝ) ≤ (Nat.card (R ⧸ I)ˣ : ℝ) := by exact_mod_cast Nat.card_pos
    have hunit : (Real.sqrt (Nat.card (R ⧸ I)ˣ : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt h1)
    have hstep := hfourier.trans (mul_le_mul_of_nonneg_right hunit (signedL2Norm_nonneg _))
    rw [one_mul, hmod_card] at hstep
    exact (inv_mul_le_iff₀ (pow_pos hcardL_pos n)).mp hstep
  have hck_eq : c ^ k * (Nat.card L : ℝ) ^ n = c ^ u * (1 + ε₀) ^ n := by
    have hcz : (c ^ k : ℝ) = c ^ (n : ℤ) * c ^ u := by
      rw [← zpow_natCast c k, hkn, zpow_add₀ hc_pos.ne']
    rw [hcz, zpow_natCast, mul_right_comm, ← mul_pow,
      div_mul_cancel₀ (1 + ε₀) hcardL_pos.ne', mul_comm]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hc_pos.le k)).trans_eq
    (by rw [← mul_assoc, hck_eq])

/-- **Per-ideal orbit estimate (`eqn:chisumomegai`, `Main_File.tex` lines 1147–1270, repaired for
arbitrary signed measures $\nu$ with explicit factor $\|\nu\|_1$)**, uniform over mixed
uniform/i.i.d. entries and over `minNonzeroEntryProb μ ≥ α₀`. -/
theorem sum_surj_orbit_l1_mul_probOrbitKer_le_of_minNonzeroEntryProb
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) (u : ℤ) {ε α₀ : ℝ}
    (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
        α₀ ≤ minNonzeroEntryProb μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
        ∀ (U : Set (Fin n × Fin k)) (ν : (Fin n → R) → ℝ),
        (∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I},
            signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) *
              probOrbitKer (mixedEntryMatrixPMF μ U) q.1) ≤
          C₁ * (1 + ε) ^ n * signedL2Norm (signedModIdeal I ν) +
            C₂ * signedL1Norm ν * ((1 + ε) * maxEntryBound R μ) ^ n := by
  have _ : Finite ω := finite_of_isCanonicalModule hω
  obtain ⟨C, hC_pos, hC⟩ := orbitLargeDevSum_mixedEntryMatrixPMF_le_of_minNonzeroEntryProb
    hω I u hε hε hα₀
  let L := dualizingSubmodule R ω I
  have hcardL_pos : (0 : ℝ) < (Nat.card L : ℝ) := by
    rw [natCard_dualizingSubmodule hω I]
    have _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    exact Nat.cast_pos.mpr Nat.card_pos
  refine ⟨((1 + ε) / (Nat.card L : ℝ)) ^ u, Real.sqrt (Nat.card L : ℝ) * C,
    zpow_pos (div_pos (by linarith) hcardL_pos) u, mul_pos (Real.sqrt_pos.mpr hcardL_pos) hC_pos,
    fun μ hI hB hα n k hkn U ν ↦ ?_⟩
  have hsplit := sum_surj_orbit_split hω I hkn (mixedEntryMatrixPMF μ U) ν hε
    (B := signedL1Norm ν) fun q ↦ by simpa [q.2] using signedL1Norm_fourierOrbitProj_le q.1 ν
  have hmom := hC μ hI hB hα n k hkn U
  rw [show 1 - betaParam R μ = maxEntryBound R μ by rw [betaParam_def]; ring,
    mul_comm (maxEntryBound R μ) (1 + ε)] at hmom
  have h1 := mul_le_mul_of_nonneg_left hmom
    (mul_nonneg (signedL1Norm_nonneg ν) (Real.sqrt_nonneg (Nat.card L : ℝ)))
  linarith

private lemma sum_surj_orbit_sub_uniform_le_of_minNonzeroEntryProb
    (hω : Module.IsCanonicalModule R ω) {I : Ideal R} (hI_ne : I ≠ ⊤) (u : ℤ) {ε α₀ : ℝ}
    (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
        α₀ ≤ minNonzeroEntryProb μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
        ∀ (U : Set (Fin n × Fin k)) (P₁ : PMF (Fin n → R)),
        (∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I},
            signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1
              (P₁.toProbDist - (uniformOfFinite (Fin n → R)).toProbDist)) *
              probOrbitKer (mixedEntryMatrixPMF μ U) q.1) ≤
          C₁ * (1 + ε) ^ n *
            signedL2Norm (signedModIdeal I
              (P₁.toProbDist - (uniformOfFinite (Fin n → R)).toProbDist)) +
            C₂ * ((1 + ε) * maxEntryBound R μ) ^ n := by
  have _ : Finite ω := finite_of_isCanonicalModule hω
  obtain ⟨C, hC_pos, hC⟩ := orbitLargeDevSum_mixedEntryMatrixPMF_le_of_minNonzeroEntryProb
    hω I u hε hε hα₀
  let L := dualizingSubmodule R ω I
  have hcardL_pos : (0 : ℝ) < (Nat.card L : ℝ) := by
    rw [natCard_dualizingSubmodule hω I]
    have _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    exact Nat.cast_pos.mpr Nat.card_pos
  refine ⟨((1 + ε) / (Nat.card L : ℝ)) ^ u, Real.sqrt (Nat.card L : ℝ) * C,
    zpow_pos (div_pos (by linarith) hcardL_pos) u, mul_pos (Real.sqrt_pos.mpr hcardL_pos) hC_pos,
    fun μ hI hB hα n k hkn U P₁ ↦ ?_⟩
  have hsplit := sum_surj_orbit_split hω I hkn (mixedEntryMatrixPMF μ U)
    (P₁.toProbDist - (uniformOfFinite (Fin n → R)).toProbDist) hε (B := 1) fun q ↦ by
      have hq_ne : q.1 ≠ homUnitOrbit.mk 0 := fun h0 ↦ hI_ne <| by
        have hr : dualizingSubmodule R ω I = ⊥ := by
          rw [← q.2, h0, homUnitOrbit.range_mk, LinearMap.range_zero]
        rw [← annihilator_dualizingSubmodule hω I, hr, Submodule.annihilator_bot]
      rw [map_sub, fourierOrbitProj_uniformOfFinite_eq_zero hq_ne hω, sub_zero, one_mul]
      simpa [q.2] using signedL1Norm_fourierOrbitProj_toProbDist_le q.1 P₁
  have hmom := hC μ hI hB hα n k hkn U
  rw [show 1 - betaParam R μ = maxEntryBound R μ by rw [betaParam_def]; ring,
    mul_comm (maxEntryBound R μ) (1 + ε)] at hmom
  have h1 := mul_le_mul_of_nonneg_left hmom (Real.sqrt_nonneg (Nat.card L : ℝ))
  linarith

private lemma tsum_orbit_eq_sum_ideal (hω : Module.IsCanonicalModule R ω) {n : ℕ}
    (f : homUnitOrbit R (Fin n → R) ω → ℝ) :
    (∑' q : homUnitOrbit R (Fin n → R) ω, f q) =
      ∑' I : Ideal R,
        ∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I}, f q.1 := by
  classical
  have _ : Finite ω := finite_of_isCanonicalModule hω
  cases nonempty_fintype R; cases nonempty_fintype (homUnitOrbit R (Fin n → R) ω)
  have _ : Finite (Ideal R) := Finite.of_injective (fun I : Ideal R ↦ (I : Set R))
    SetLike.coe_injective
  cases nonempty_fintype (Ideal R)
  let e : (Σ I : Ideal R, {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I})
      ≃ homUnitOrbit R (Fin n → R) ω :=
    { toFun := fun p ↦ p.2.1
      invFun := fun q ↦ ⟨q.annIdeal, ⟨q, homUnitOrbit.range_eq_dualizingSubmodule_annIdeal hω q⟩⟩
      left_inv := fun ⟨I, ⟨q, hq⟩⟩ ↦ by
        have hI : q.annIdeal = I := by
          rw [homUnitOrbit.annIdeal_def, hq, annihilator_dualizingSubmodule hω I]
        subst hI; rfl
      right_inv := fun _ ↦ rfl }
  rw [tsum_fintype, tsum_fintype]; simp_rw [tsum_fintype]
  rw [← e.sum_comp f, Fintype.sum_sigma]; rfl

end FixedCanonical

private theorem exists_canonicalModule_finiteLocal.{u} (R : Type u) [CommRing R] [IsLocalRing R]
    [Finite R] :
    ∃ (ω : Type u) (_ : AddCommGroup ω) (_ : Module R ω), Module.IsCanonicalModule R ω := by
  have _ : Finite (Submodule R R) :=
    Finite.of_injective (fun N : Submodule R R ↦ (N : Set R)) SetLike.coe_injective
  have _ : IsArtinianRing R := Finite.to_wellFoundedLT
  obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope R (IsLocalRing.ResidueField R)
  have hfinLen : IsFiniteLength R E := by
    rw [← Module.length_ne_top_iff, ← (LinearMap.ringLmapEquivSelf R R E).length_eq,
      hι.length_linearMap R, Module.length_ne_top_iff]
    exact (isArtinianRing_iff_isFiniteLength (R := R)).mp inferInstance
  have _ : IsNoetherian R E := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinLen).1
  have hBaer : Module.Baer R E := Module.Baer.iff_injective.mpr hι.moduleInjective
  have _ : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal R).out
  have hSoc : Module.length R
      (Submodule.torsionBySet R E (IsLocalRing.maximalIdeal R)) = 1 := by
    rw [← ((IsLocalRing.maximalIdeal R).quotientLinearMapEquivTorsionBySet E).length_eq,
      hι.length_linearMap (R ⧸ IsLocalRing.maximalIdeal R), Module.length_eq_one]
  exact ⟨E, inferInstance, inferInstance,
    Module.isCanonicalModule_iff_torsionBySet.mpr ⟨inferInstance, hBaer, hSoc⟩⟩

/-- **Repaired Lemma `lem:centralinequality`** (`Main_File.tex`, `eqn:centralinequality`,
lines 861–900): for any arbitrary signed measure $\nu$ on $R^n$,
$\sum_M \mathbb{P}(M_{n,k}=M) \|\mathrm{proj}_{\mathrm{im}(M)} \nu\|_1 \le
C_1 (1 + \varepsilon)^n \sum_{I \subseteq R} \|\nu \bmod I\|_2 +
C_2 \|\nu\|_1 ((1 + \varepsilon) \mathrm{maxEntryBound}(R, \mu))^n$,
uniformly in `U` and in `minNonzeroEntryProb μ ≥ α₀`. -/
theorem centralInequality_signed_of_minNonzeroEntryProb (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℤ) {ε α₀ : ℝ} (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
        α₀ ≤ minNonzeroEntryProb μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
        ∀ (U : Set (Fin n × Fin k)) (ν : (Fin n → R) → ℝ),
        (∑' M : Matrix (Fin n) (Fin k) R,
            (mixedEntryMatrixPMF μ U).toProbDist M *
              signedL1Norm (cosetAvgProj (matrixColSpan M) ν)) ≤
          C₁ * (1 + ε) ^ n * (∑' I : Ideal R, signedL2Norm (signedModIdeal I ν)) +
            C₂ * signedL1Norm ν * ((1 + ε) * maxEntryBound R μ) ^ n := by
  classical
  obtain ⟨ω, _, _, hω⟩ := exists_canonicalModule_finiteLocal R
  have _ : Finite (Ideal R) := Finite.of_injective (fun I : Ideal R ↦ (I : Set R))
    SetLike.coe_injective
  cases nonempty_fintype (Ideal R)
  choose c₁ c₂ hc₁_pos hc₂_pos hc using fun I : Ideal R ↦
    sum_surj_orbit_l1_mul_probOrbitKer_le_of_minNonzeroEntryProb hω I u hε hα₀
  let C₁ : ℝ := ∑ I : Ideal R, c₁ I
  let C₂ : ℝ := ∑ I : Ideal R, c₂ I
  refine ⟨C₁, C₂, Finset.sum_pos (fun I _ ↦ hc₁_pos I) ⟨⊥, Finset.mem_univ _⟩,
    Finset.sum_pos (fun I _ ↦ hc₂_pos I) ⟨⊥, Finset.mem_univ _⟩, fun μ hI hB hα n k hkn U ν ↦ ?_⟩
  refine (sum_cosetAvgProj_l1_le_orbit hω (mixedEntryMatrixPMF μ U) ν).trans ?_
  rw [tsum_orbit_eq_sum_ideal hω, tsum_fintype, tsum_fintype]
  refine (Finset.sum_le_sum fun I _ ↦ hc I μ hI hB hα n k hkn U ν).trans ?_
  rw [Finset.sum_add_distrib]
  have hpart1 : (∑ I : Ideal R, c₁ I * (1 + ε) ^ n * signedL2Norm (signedModIdeal I ν)) ≤
      C₁ * (1 + ε) ^ n * ∑ I : Ideal R, signedL2Norm (signedModIdeal I ν) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun J _ ↦ (hc₁_pos J).le) (Finset.mem_univ I))
        (pow_nonneg (by linarith) n)) (signedL2Norm_nonneg _)
  have hpart2 : (∑ I : Ideal R, c₂ I * signedL1Norm ν * ((1 + ε) * maxEntryBound R μ) ^ n) =
      C₂ * signedL1Norm ν * ((1 + ε) * maxEntryBound R μ) ^ n := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
  linarith

/-- **Lemma `lem:centralinequality` for $\nu = P_1 - \mathrm{Unif}(R^n)$** (`Main_File.tex`,
lines 861–908): the unscaled bound holds without an extra $\|\nu\|_1$ factor, summing over proper
ideals $I \neq \top$. -/
theorem centralInequality_sub_uniform_of_minNonzeroEntryProb (R : Type*) [CommRing R]
    [IsLocalRing R] [Finite R] (u : ℤ) {ε α₀ : ℝ} (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
        α₀ ≤ minNonzeroEntryProb μ → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
        ∀ (U : Set (Fin n × Fin k)) (P₁ : PMF (Fin n → R)),
        (∑' M : Matrix (Fin n) (Fin k) R,
            (mixedEntryMatrixPMF μ U).toProbDist M *
              signedL1Norm (cosetAvgProj (matrixColSpan M)
                (P₁.toProbDist - (uniformOfFinite (Fin n → R)).toProbDist))) ≤
          C₁ * (1 + ε) ^ n *
            (∑' I : {I : Ideal R // I ≠ ⊤},
              signedL2Norm (signedModIdeal I.1
                (P₁.toProbDist - (uniformOfFinite (Fin n → R)).toProbDist))) +
            C₂ * ((1 + ε) * maxEntryBound R μ) ^ n := by
  classical
  obtain ⟨ω, _, _, hω⟩ := exists_canonicalModule_finiteLocal R
  have _ : Finite (Ideal R) := Finite.of_injective (fun I : Ideal R ↦ (I : Set R))
    SetLike.coe_injective
  cases nonempty_fintype (Ideal R)
  choose c₁ c₂ hc₁_pos hc₂_pos hc using fun I : {I : Ideal R // I ≠ ⊤} ↦
    sum_surj_orbit_sub_uniform_le_of_minNonzeroEntryProb hω I.2 u hε hα₀
  let C₁ : ℝ := ∑ I : {I : Ideal R // I ≠ ⊤}, c₁ I
  let C₂ : ℝ := ∑ I : {I : Ideal R // I ≠ ⊤}, c₂ I
  refine ⟨C₁, C₂, Finset.sum_pos (fun I _ ↦ hc₁_pos I) ⟨⟨⊥, bot_ne_top⟩, Finset.mem_univ _⟩,
    Finset.sum_pos (fun I _ ↦ hc₂_pos I) ⟨⟨⊥, bot_ne_top⟩, Finset.mem_univ _⟩,
    fun μ hI hB hα n k hkn U P₁ ↦ ?_⟩
  let ν : (Fin n → R) → ℝ := P₁.toProbDist - (uniformOfFinite (Fin n → R)).toProbDist
  have hmass : signedTotalMass ν = 0 := by
    rw [signedTotalMass_sub, signedTotalMass_toProbDist, signedTotalMass_toProbDist, sub_self]
  refine (sum_cosetAvgProj_l1_le_orbit hω (mixedEntryMatrixPMF μ U) ν).trans ?_
  rw [tsum_orbit_eq_sum_ideal hω, tsum_fintype, tsum_fintype]
  have htop_zero :
      (∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω ⊤},
        signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) *
          probOrbitKer (mixedEntryMatrixPMF μ U) q.1) = 0 := by
    have hterm : ∀ q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω ⊤},
        signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) *
          probOrbitKer (mixedEntryMatrixPMF μ U) q.1 = 0 := fun q ↦ by
      have hq0 : q.1 = homUnitOrbit.mk 0 := by
        induction hq : q.1 using homUnitOrbit.ind with
        | h χ =>
          have hr : LinearMap.range χ = ⊥ := by
            have h1 : q.1.range = ⊥ := by
              rw [q.2, ← dualizingSubmodule_annihilator_eq hω (⊥ : Submodule R ω),
                Submodule.annihilator_bot]
            simpa [hq, homUnitOrbit.range_mk] using h1
          rw [LinearMap.range_eq_bot.mp hr]
      rw [hq0, fourierOrbitProj_zero_of_signedTotalMass_eq_zero hmass, signedL1Norm_zero, zero_mul]
    simp [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⊤ : Ideal R)), htop_zero, zero_add]
  have hsub : (∑ I ∈ Finset.univ.erase (⊤ : Ideal R),
      ∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I},
        signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) *
          probOrbitKer (mixedEntryMatrixPMF μ U) q.1) =
      ∑ I : {I : Ideal R // I ≠ ⊤},
        ∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I.1},
          signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) *
            probOrbitKer (mixedEntryMatrixPMF μ U) q.1 :=
    Finset.sum_subtype (Finset.univ.erase (⊤ : Ideal R)) (by simp)
      (fun I : Ideal R ↦
        ∑' q : {q : homUnitOrbit R (Fin n → R) ω // q.range = dualizingSubmodule R ω I},
          signedL1Norm (fourierOrbitProj R (Fin n → R) ω q.1 ν) *
            probOrbitKer (mixedEntryMatrixPMF μ U) q.1)
  rw [hsub]
  refine (Finset.sum_le_sum fun I _ ↦ hc I μ hI hB hα n k hkn U P₁).trans ?_
  rw [Finset.sum_add_distrib]
  have hpart1 : (∑ I : {I : Ideal R // I ≠ ⊤},
      c₁ I * (1 + ε) ^ n * signedL2Norm (signedModIdeal I.1 ν)) ≤
      C₁ * (1 + ε) ^ n * ∑ I : {I : Ideal R // I ≠ ⊤}, signedL2Norm (signedModIdeal I.1 ν) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun J _ ↦ (hc₁_pos J).le) (Finset.mem_univ I))
        (pow_nonneg (by linarith) n)) (signedL2Norm_nonneg _)
  have hpart2 : (∑ I : {I : Ideal R // I ≠ ⊤}, c₂ I * ((1 + ε) * maxEntryBound R μ) ^ n) =
      C₂ * ((1 + ε) * maxEntryBound R μ) ^ n := by rw [← Finset.sum_mul]
  linarith

end CentralInequality

/-! ### 4. Quantitative and qualitative column-swapping estimates (§2.2) -/

section ColumnSwappingEstimates

/-- The exponential decay base
$\max(\|\xi \bmod \mathfrak{m}\|_2, \|\xi \bmod \mathfrak{m}\|_\infty,
1/\mathrm{char}(R/\mathfrak{m}))$ (`Main_File.tex`, lines 481–487). -/
noncomputable def maxL2LinfBound (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) : ℝ :=
  max (signedL2Norm (residueModPMF R μ).toProbDist) (maxEntryBound R μ)

lemma maxL2LinfBound_def (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    maxL2LinfBound R μ = max (signedL2Norm (residueModPMF R μ).toProbDist) (maxEntryBound R μ) :=
  rfl

lemma maxL2LinfBound_pos (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    0 < maxL2LinfBound R μ := lt_max_of_lt_right (maxEntryBound_pos R μ)

lemma le_maxL2LinfBound_l2 (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    signedL2Norm (residueModPMF R μ).toProbDist ≤ maxL2LinfBound R μ := le_max_left _ _

lemma le_maxL2LinfBound_maxEntryBound (R : Type*) [CommRing R] [IsLocalRing R] (μ : PMF R) :
    maxEntryBound R μ ≤ maxL2LinfBound R μ := le_max_right _ _

/-- **Remark (`Main_File.tex`, lines 489–494)**: under `NotIdealCosetSupported R μ`,
`maxL2LinfBound R μ < 1`. -/
theorem maxL2LinfBound_lt_one {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) : maxL2LinfBound R μ < 1 := by
  have hmax : maxEntryBound R μ < 1 := maxEntryBound_lt_one hI
  have hlinf : pmfLinfNorm (residueModPMF R μ) < 1 := lt_of_le_of_lt (le_max_left _ _) hmax
  have hl2 : signedL2Norm (residueModPMF R μ).toProbDist < 1 := by
    have _ : Finite (IsLocalRing.ResidueField R) :=
      Finite.of_surjective _ IsLocalRing.residue_surjective
    cases nonempty_fintype (IsLocalRing.ResidueField R)
    have hsq : signedL2Norm (residueModPMF R μ).toProbDist ^ 2 ≤
        pmfLinfNorm (residueModPMF R μ) := by
      rw [signedL2Norm_sq, signedInner_eq_sum]
      calc
        ∑ x : IsLocalRing.ResidueField R,
            (residueModPMF R μ).toProbDist x * (residueModPMF R μ).toProbDist x
            ≤ ∑ x : IsLocalRing.ResidueField R,
                pmfLinfNorm (residueModPMF R μ) * (residueModPMF R μ).toProbDist x :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
                (le_pmfLinfNorm _ x) (PMF.toProbDist_nonneg _ x)
        _ = pmfLinfNorm (residueModPMF R μ) := by
              rw [← Finset.mul_sum, ← signedTotalMass_eq_sum, signedTotalMass_toProbDist, mul_one]
    nlinarith [signedL2Norm_nonneg (residueModPMF R μ).toProbDist, hsq.trans_lt hlinf]
  exact max_lt hl2 hmax

private lemma iidVecPMF_map_entrywise {α β : Type*} (f : α → β) (μ : PMF α) :
    ∀ n : ℕ, (iidVecPMF n μ).map (fun v : Fin n → α ↦ fun i ↦ f (v i)) =
      iidVecPMF n (μ.map f)
  | 0 => by
    ext v; classical
    have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hv
    rw [iidVecPMF_zero, iidVecPMF_zero, PMF.map_apply, PMF.pure_apply_self]
    rw [tsum_eq_single Fin.elim0]
    · have h0 : Fin.elim0 = (fun i : Fin 0 ↦ f (Fin.elim0 i)) := funext fun i ↦ Fin.elim0 i
      simp [h0]
    · intro a ha; exact absurd (funext fun i ↦ Fin.elim0 i) ha
  | n + 1 => by
    rw [iidVecPMF_succ, iidVecPMF_succ, PMF.map_bind, PMF.bind_map]
    refine congr_arg μ.bind (funext fun r ↦ ?_)
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, ← iidVecPMF_map_entrywise f μ n, PMF.map_comp]
    congr 1; ext v i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private lemma uniformOfFinite_map_mkQ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Finite M] (N : Submodule R M) [Finite (M ⧸ N)] :
    (uniformOfFinite M).map N.mkQ = uniformOfFinite (M ⧸ N) := by
  classical
  cases nonempty_fintype M
  cases nonempty_fintype (M ⧸ N)
  ext q; rw [PMF.map_apply, uniformOfFinite_apply]; simp_rw [uniformOfFinite_apply]
  obtain ⟨x₀, rfl⟩ := Submodule.mkQ_surjective N q
  let eFib : N ≃ {x : M // N.mkQ x₀ = N.mkQ x} :=
    { toFun := fun b ↦ ⟨x₀ + b.1, by
        rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero N).mpr b.2, add_zero]⟩
      invFun := fun y ↦ ⟨y.1 - x₀, by
        have h := congr_arg (· - N.mkQ x₀) y.2.symm
        rw [← map_sub, sub_self] at h; exact (Submodule.Quotient.mk_eq_zero N).mp h⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  have hcard_f : (Finset.univ.filter (fun x : M ↦ N.mkQ x₀ = N.mkQ x)).card = Nat.card N := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eFib]
  have hcard_tot : Nat.card M = Nat.card (M ⧸ N) * Nat.card N := by
    let s : (M ⧸ N) → M := Function.surjInv (Submodule.mkQ_surjective N)
    have hs : ∀ q, N.mkQ (s q) = q := Function.surjInv_eq (Submodule.mkQ_surjective N)
    let e : M ≃ (M ⧸ N) × N :=
      { toFun := fun x ↦ (N.mkQ x, ⟨x - s (N.mkQ x), by
          rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mkQ_apply, map_sub, hs, sub_self]⟩)
        invFun := fun p ↦ s p.1 + p.2.1
        left_inv := fun x ↦ by simp
        right_inv := fun ⟨q, b⟩ ↦ by
          have hq : N.mkQ (s q + b.1) = q := by
            rw [map_add, hs, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr b.2,
              add_zero]
          exact Prod.ext hq (Subtype.ext (by simp [hq])) }
    rw [Nat.card_congr e, Nat.card_prod]
  rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_f, hcard_tot,
    Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((Nat.card (M ⧸ N) : ℝ≥0∞)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _),
    one_mul]

private lemma signedL2Norm_signedModIdeal_iid_sub_uniform_le {R : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] {I : Ideal R} (hI_ne : I ≠ ⊤) (μ : PMF R) (n : ℕ) :
    signedL2Norm (signedModIdeal I
      ((iidVecPMF n μ).toProbDist - (uniformOfFinite (Fin n → R)).toProbDist)) ≤
      signedL2Norm (residueModPMF R μ).toProbDist ^ n := by
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  let N : Submodule R (Fin n → R) := I • (⊤ : Submodule R (Fin n → R))
  let M_max : Submodule R (Fin n → R) :=
    IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin n → R))
  have _ : Finite ((Fin n → R) ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
  have hN_le : N ≤ M_max := Submodule.smul_mono_left (IsLocalRing.le_maximalIdeal hI_ne)
  rw [signedModIdeal_def, signedModSubmodule_def, signedPushforward_sub, ← toProbDist_map,
    ← toProbDist_map, uniformOfFinite_map_mkQ (R := R) N]
  refine (signedL2Norm_sub_uniformOfFinite_le _).trans ?_
  let fmax : (Fin n → R) →ₗ[R] (Fin n → IsLocalRing.ResidueField R) :=
    { toFun := fun v i ↦ IsLocalRing.residue R (v i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Algebra.smul_def] }
  have hker : M_max ≤ LinearMap.ker fmax := by
    rw [Submodule.smul_le]; intro r hr w _; ext i
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (r * w i) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((IsLocalRing.maximalIdeal R).mul_mem_right _ hr)
  let g : ((Fin n → R) ⧸ N) → (Fin n → IsLocalRing.ResidueField R) :=
    Submodule.liftQ N fmax (hN_le.trans hker)
  have hpush := signedL2Norm_toProbDist_le_map g ((iidVecPMF n μ).map N.mkQ)
  rw [PMF.map_comp, show g ∘ N.mkQ = fun v i ↦ IsLocalRing.residue R (v i) from
      funext fun _ ↦ funext fun _ ↦ rfl,
    iidVecPMF_map_entrywise (IsLocalRing.residue R) μ n] at hpush
  refine hpush.trans_eq ?_
  rw [← residueModPMF_def, show (iidVecPMF n (residueModPMF R μ)).toProbDist =
      fun v : Fin n → IsLocalRing.ResidueField R ↦
        ∏ i : Fin n, (residueModPMF R μ).toProbDist (v i) from
      funext fun v ↦ toProbDist_iidVecPMF n (residueModPMF R μ) v,
    signedL2Norm_pi_const_prod]

/-- **Quantitative Column-Swapping Estimate (`thm:quantheorem`, `Main_File.tex` lines 496–510)**,
uniform over mixed uniform/i.i.d. entries `U : Set (Fin n × Fin k)` and over distributions `μ`
with `minNonzeroEntryProb μ ≥ α₀` and `maxL2LinfBound R μ ≤ θ₀ < θ`. -/
theorem columnSwapping_quant_mixed_of_minNonzeroEntryProb (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℤ) {θ₀ θ α₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < θ) (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroEntryProb μ → maxL2LinfBound R μ ≤ θ₀ →
      ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u → ∀ U : Set (Fin n × Fin k),
      (∑' M : Matrix (Fin n) (Fin k) R,
          (mixedEntryMatrixPMF μ U).toProbDist M *
            pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF n μ))
              (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin n → R)))) ≤
        C * θ ^ n := by
  classical
  let ε : ℝ := θ / θ₀ - 1
  have hε_pos : 0 < ε := by dsimp only [ε]; rw [sub_pos, one_lt_div hθ₀_pos]; exact hθ₀_lt
  have h1ε : 1 + ε = θ / θ₀ := by dsimp only [ε]; ring
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hcent⟩ :=
    centralInequality_sub_uniform_of_minNonzeroEntryProb R u hε_pos hα₀
  have _ : Finite (Ideal R) := Finite.of_injective (fun I : Ideal R ↦ (I : Set R))
    SetLike.coe_injective
  cases nonempty_fintype (Ideal R)
  let N_id : ℝ := (Fintype.card {I : Ideal R // I ≠ ⊤} : ℝ)
  have hN_pos : 0 < N_id := by
    have _ : Nonempty {I : Ideal R // I ≠ ⊤} := ⟨⟨⊥, bot_ne_top⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨C₁ * N_id + C₂, by positivity, fun μ hI hB hα hθ₀ n k hkn U ↦ ?_⟩
  simp_rw [pmfTvDist_pmfAddUniformSubmodule]
  refine (hcent μ hI hB hα n k hkn U (iidVecPMF n μ)).trans ?_
  have hl2_le : signedL2Norm (residueModPMF R μ).toProbDist ≤ θ₀ :=
    (le_maxL2LinfBound_l2 R μ).trans hθ₀
  have hmax_le : maxEntryBound R μ ≤ θ₀ := (le_maxL2LinfBound_maxEntryBound R μ).trans hθ₀
  have hsum_le : (∑' I : {I : Ideal R // I ≠ ⊤},
      signedL2Norm (signedModIdeal I.1
        ((iidVecPMF n μ).toProbDist - (uniformOfFinite (Fin n → R)).toProbDist))) ≤
      N_id * θ₀ ^ n := by
    rw [tsum_fintype]
    exact (Finset.sum_le_sum fun I _ ↦
      (signedL2Norm_signedModIdeal_iid_sub_uniform_le I.2 μ n).trans
        (pow_le_pow_left₀ (signedL2Norm_nonneg _) hl2_le n)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hprod1 : (1 + ε) ^ n * θ₀ ^ n = θ ^ n := by
    rw [← mul_pow, h1ε, div_mul_cancel₀ θ hθ₀_pos.ne']
  have hprod2 : ((1 + ε) * maxEntryBound R μ) ^ n ≤ θ ^ n :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (maxEntryBound_pos R μ).le) (by
      rw [h1ε]
      exact (mul_le_mul_of_nonneg_left hmax_le (div_nonneg (by linarith) hθ₀_pos.le)).trans_eq
        (div_mul_cancel₀ θ hθ₀_pos.ne')) n
  calc
    C₁ * (1 + ε) ^ n * (∑' I : {I : Ideal R // I ≠ ⊤},
        signedL2Norm (signedModIdeal I.1
          ((iidVecPMF n μ).toProbDist - (uniformOfFinite (Fin n → R)).toProbDist))) +
      C₂ * ((1 + ε) * maxEntryBound R μ) ^ n
        ≤ C₁ * (1 + ε) ^ n * (N_id * θ₀ ^ n) + C₂ * θ ^ n := by gcongr
    _ = (C₁ * N_id + C₂) * θ ^ n := by
          rw [show C₁ * (1 + ε) ^ n * (N_id * θ₀ ^ n) =
            C₁ * N_id * ((1 + ε) ^ n * θ₀ ^ n) by ring, hprod1]; ring

variable {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]

/-- **Quantitative Column-Swapping Estimate (`thm:quantheorem`)** for a fixed entry distribution
`μ` and any subset `U` of uniformized matrix entries, with constant `C` independent of `U`. -/
theorem columnSwapping_quant_mixed {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u → ∀ U : Set (Fin n × Fin k),
      (∑' M : Matrix (Fin n) (Fin k) R,
          (mixedEntryMatrixPMF μ U).toProbDist M *
            pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF n μ))
              (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin n → R)))) ≤
        C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := columnSwapping_quant_mixed_of_minNonzeroEntryProb R u
    (maxL2LinfBound_pos R μ) hθ (minNonzeroEntryProb_pos μ)
  exact ⟨C, hC_pos, fun n k hkn U ↦ hC μ hI hB le_rfl le_rfl n k hkn U⟩

/-- **Quantitative Column-Swapping Estimate (`thm:quantheorem`)** for pure i.i.d. matrices. -/
theorem columnSwapping_quant {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      (∑' M : Matrix (Fin n) (Fin k) R,
          (iidMatrixPMF n k μ).toProbDist M *
            pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF n μ))
              (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin n → R)))) ≤
        C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := columnSwapping_quant_mixed hI hB u hθ
  exact ⟨C, hC_pos, fun n k hkn ↦ by simpa [mixedEntryMatrixPMF_empty] using hC n k hkn ∅⟩

/-- **Qualitative Column-Swapping Estimate (`thm:qualtheorem`, `Main_File.tex` lines 431–459)**
for mixed uniform/i.i.d. entries. -/
theorem columnSwapping_qual_mixed {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      ∀ U : Set (Fin n × Fin k),
        (∑' M : Matrix (Fin n) (Fin k) R,
            (mixedEntryMatrixPMF μ U).toProbDist M *
              pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF n μ))
                (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin n → R)))) ≤
          C * θ ^ n := by
  let θ : ℝ := (maxL2LinfBound R μ + 1) / 2
  have hlt : maxL2LinfBound R μ < 1 := maxL2LinfBound_lt_one hI
  have hθ_gt : maxL2LinfBound R μ < θ := by dsimp only [θ]; linarith
  obtain ⟨C, hC_pos, hC⟩ := columnSwapping_quant_mixed hI hB u hθ_gt
  exact ⟨θ, C, (maxL2LinfBound_pos R μ).trans hθ_gt, by dsimp only [θ]; linarith, hC_pos, hC⟩

/-- **Qualitative Column-Swapping Estimate (`thm:qualtheorem`)** for pure i.i.d. matrices. -/
theorem columnSwapping_qual {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      (∑' M : Matrix (Fin n) (Fin k) R,
          (iidMatrixPMF n k μ).toProbDist M *
            pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF n μ))
              (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin n → R)))) ≤
        C * θ ^ n := by
  obtain ⟨θ, C, hθ_pos, hθ_lt, hC_pos, hC⟩ := columnSwapping_qual_mixed hI hB u
  exact ⟨θ, C, hθ_pos, hθ_lt, hC_pos, fun n k hkn ↦ by
    simpa [mixedEntryMatrixPMF_empty] using hC n k hkn ∅⟩

end ColumnSwappingEstimates

/-! ### 5. Upper-unitriangular double-coset quotient (§2.2.1, lines 716–729) -/

section UnitUpperTriDoubleCoset

/-- Equivalence relation on `Matrix (Fin k) (Fin l) R` for the two-sided action of
`TauCeti.upperUnitriangularGroup (Fin k) R` and `TauCeti.upperUnitriangularGroup (Fin l) R`. -/
def unitUpperTriDoubleCosetSetoid (R : Type*) [Ring R] (k l : ℕ) :
    Setoid (Matrix (Fin k) (Fin l) R) where
  r A B := ∃ (g₁ : TauCeti.upperUnitriangularGroup (Fin k) R)
      (g₂ : TauCeti.upperUnitriangularGroup (Fin l) R),
    ((g₁ : GL (Fin k) R) : Matrix (Fin k) (Fin k) R) * A *
      ((g₂ : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) = B
  iseqv :=
    { refl := fun A ↦ ⟨1, 1, by simp⟩
      symm := by
        rintro A B ⟨g₁, g₂, rfl⟩
        refine ⟨g₁⁻¹, g₂⁻¹, ?_⟩
        calc
          (((g₁⁻¹ : TauCeti.upperUnitriangularGroup (Fin k) R) : GL (Fin k) R) :
              Matrix (Fin k) (Fin k) R) *
              ((((g₁ : GL (Fin k) R) : Matrix (Fin k) (Fin k) R) * A *
                ((g₂ : GL (Fin l) R) : Matrix (Fin l) (Fin l) R))) *
              (((g₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin l) R) : GL (Fin l) R) :
                Matrix (Fin l) (Fin l) R)
              = ((((g₁⁻¹ : GL (Fin k) R) : Matrix (Fin k) (Fin k) R) *
                  ((g₁ : GL (Fin k) R) : Matrix (Fin k) (Fin k) R)) * A) *
                  (((g₂ : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) *
                    ((g₂⁻¹ : GL (Fin l) R) : Matrix (Fin l) (Fin l) R)) := by
                  simp only [Subgroup.coe_inv, Matrix.mul_assoc]
          _ = A := by
                simp only [← Units.val_mul, inv_mul_cancel, mul_inv_cancel, Units.val_one,
                  Matrix.one_mul, Matrix.mul_one]
      trans := by
        rintro A B C ⟨g₁, g₂, rfl⟩ ⟨h₁, h₂, rfl⟩
        exact ⟨h₁ * g₁, g₂ * h₂, by simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]⟩ }

/-- The double-coset quotient $T_k \backslash \mathrm{Mat}_{k,l}(R) / T_l$. -/
def UnitUpperTriDoubleCoset (R : Type*) [Ring R] (k l : ℕ) : Type _ :=
  Quotient (unitUpperTriDoubleCosetSetoid R k l)

lemma unitUpperTriDoubleCoset_def (R : Type*) [Ring R] (k l : ℕ) :
    UnitUpperTriDoubleCoset R k l = Quotient (unitUpperTriDoubleCosetSetoid R k l) := rfl

/-- Projection $t : \mathrm{Mat}_{k,l}(R) \to T_k \backslash \mathrm{Mat}_{k,l}(R) / T_l$. -/
def unitUpperTriDoubleCosetMk {R : Type*} [Ring R] {k l : ℕ}
    (A : Matrix (Fin k) (Fin l) R) : UnitUpperTriDoubleCoset R k l :=
  Quotient.mk (unitUpperTriDoubleCosetSetoid R k l) A

lemma unitUpperTriDoubleCosetMk_def {R : Type*} [Ring R] {k l : ℕ}
    (A : Matrix (Fin k) (Fin l) R) :
    unitUpperTriDoubleCosetMk A = Quotient.mk (unitUpperTriDoubleCosetSetoid R k l) A := rfl

/-- Right multiplication by an upper-unitriangular matrix preserves `unitUpperTriDoubleCosetMk`. -/
theorem unitUpperTriDoubleCosetMk_mul_right {R : Type*} [Ring R] {k l : ℕ}
    (A : Matrix (Fin k) (Fin l) R) (g : TauCeti.upperUnitriangularGroup (Fin l) R) :
    unitUpperTriDoubleCosetMk (A * ((g : GL (Fin l) R) : Matrix (Fin l) (Fin l) R)) =
      unitUpperTriDoubleCosetMk A :=
  (Quotient.sound (s := unitUpperTriDoubleCosetSetoid R k l) ⟨1, g, by simp⟩).symm

/-- Adding a linear combination of the columns of `M` to the appended last column of `[M | v]`
is realized by right multiplication in `TauCeti.upperUnitriangularGroup (Fin (m + 1)) R`,
hence preserves `unitUpperTriDoubleCosetMk`. -/
theorem unitUpperTriDoubleCosetMk_appendCol_add {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) {b : Fin n → R} (hb : b ∈ matrixColSpan M) :
    unitUpperTriDoubleCosetMk (appendCol M (v + b)) =
      unitUpperTriDoubleCosetMk (appendCol M v) := by
  obtain ⟨c, rfl⟩ := (mem_matrixColSpan_iff M b).mp hb
  have hU_ut := lastColShearMatrix_isUpperUnitriangular c
  let g : TauCeti.upperUnitriangularGroup (Fin (m + 1)) R :=
    ⟨hU_ut.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU_ut⟩
  have hmul : appendCol M (v + M *ᵥ c) =
      appendCol M v * ((g : GL (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
    change appendCol M (v + M *ᵥ c) = appendCol M v * (hU_ut.toGL : Matrix _ _ R)
    rw [hU_ut.coe_toGL, appendCol_mul_lastColShearMatrix]
  rw [hmul, unitUpperTriDoubleCosetMk_mul_right]

/-- **Upper-unitriangular double-quotient corollary (`Main_File.tex`, lines 724–729)**:
swapping the last column of `[M | v₁]` to `[M | v₀]` under $t : \mathrm{Mat}_{n, k+1}(R) \to
T_n \backslash \mathrm{Mat}_{n, k+1}(R) / T_{k+1}$ has TV distance $O(\theta^n)$, uniformly in any
subset `U` of uniformized entries of `M`. -/
theorem pmfTvDist_unitUpperTriDoubleCoset_appendCol_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u → ∀ U : Set (Fin n × Fin k),
      pmfTvDist
        ((pmfAppendCol (mixedEntryMatrixPMF μ U) (iidVecPMF n μ)).map unitUpperTriDoubleCosetMk)
        ((pmfAppendCol (mixedEntryMatrixPMF μ U)
          (uniformOfFinite (Fin n → R))).map unitUpperTriDoubleCosetMk) ≤
        C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := columnSwapping_quant_mixed hI hB u hθ
  exact ⟨C, hC_pos, fun n k hkn U ↦
    (pmfTvDist_pmfAppendCol_map_le (mixedEntryMatrixPMF μ U) (iidVecPMF n μ)
      (uniformOfFinite (Fin n → R)) fun M v b ↦
        unitUpperTriDoubleCosetMk_appendCol_add M v b.2).trans (hC n k hkn U)⟩

end UnitUpperTriDoubleCoset

/-! ### 6. Source discrepancy counterexample (`lem:centralinequality`) -/

section Counterexamples

/-- Bernoulli($1/4$) distribution on `ZMod 2`, giving mass `3/4` to `0` and `1/4` to `1`. -/
noncomputable def bernoulliQuarterZMod2 : PMF (ZMod 2) :=
  PMF.ofFintype (fun x : ZMod 2 ↦ if x = 0 then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞)) (by
    have hsum : (∑ a : ZMod 2, if a = 0 then (3 / 4 : ℝ≥0∞) else 1 / 4) =
        (if (0 : ZMod 2) = 0 then (3 / 4 : ℝ≥0∞) else 1 / 4) +
        (if (1 : ZMod 2) = 0 then (3 / 4 : ℝ≥0∞) else 1 / 4) :=
      Fin.sum_univ_two fun a : ZMod 2 ↦ if a = 0 then (3 / 4 : ℝ≥0∞) else 1 / 4
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [hsum, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h h10,
      ← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])

private lemma bernoulliQuarterZMod2_zero : bernoulliQuarterZMod2 0 = 3 / 4 := by
  simp [bernoulliQuarterZMod2]

private lemma bernoulliQuarterZMod2_one : bernoulliQuarterZMod2 1 = 1 / 4 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [bernoulliQuarterZMod2, h10]

private lemma bernoulliQuarterZMod2_toProbDist_zero :
    bernoulliQuarterZMod2.toProbDist 0 = 3 / 4 := by
  rw [PMF.toProbDist_apply, bernoulliQuarterZMod2_zero]; norm_num

private lemma bernoulliQuarterZMod2_toProbDist_one :
    bernoulliQuarterZMod2.toProbDist 1 = 1 / 4 := by
  rw [PMF.toProbDist_apply, bernoulliQuarterZMod2_one]; norm_num

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx : x.val < 2 := ZMod.val_lt x
  have h01 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h01 with h0 | h1
  · left; simpa [h0] using (ZMod.natCast_zmod_val x).symm
  · right; simpa [h1] using (ZMod.natCast_zmod_val x).symm

private lemma bernoulliQuarterZMod2_notIdeal :
    NotIdealCosetSupported (ZMod 2) bernoulliQuarterZMod2 := by
  refine notIdealCosetSupported_iff_exists_isUnit_sub.mpr ⟨0, ?_, 1, ?_, by simp⟩
  · rw [PMF.mem_support_iff, bernoulliQuarterZMod2_zero]; norm_num
  · rw [PMF.mem_support_iff, bernoulliQuarterZMod2_one]; norm_num

private lemma bernoulliQuarterZMod2_notAffine :
    NotAffineSubringSupported (ZMod 2) bernoulliQuarterZMod2 := fun B hB _ _ _ ↦ hB <|
  eq_top_iff.mpr fun x _ ↦ by
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · exact B.zero_mem
    · exact B.one_mem

private lemma bernoulliQuarterZMod2_maxEntryBound :
    maxEntryBound (ZMod 2) bernoulliQuarterZMod2 = 3 / 4 := by
  rw [maxEntryBound_def]
  have hres : pmfLinfNorm (residueModPMF (ZMod 2) bernoulliQuarterZMod2) = 3 / 4 := by
    have hbij : Function.Bijective (IsLocalRing.residue (ZMod 2)) :=
      ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩
    rw [residueModPMF_def, pmfLinfNorm_map_of_bijective _ hbij]
    apply le_antisymm
    · rw [pmfLinfNorm_def]; refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨x, rfl⟩
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · rw [bernoulliQuarterZMod2_toProbDist_zero]
      · rw [bernoulliQuarterZMod2_toProbDist_one]; norm_num
    · rw [← bernoulliQuarterZMod2_toProbDist_zero]; exact le_pmfLinfNorm _ 0
  have hchar : ringChar (IsLocalRing.ResidueField (ZMod 2)) = 2 := by
    have h2 : CharP (IsLocalRing.ResidueField (ZMod 2)) 2 := ⟨fun n ↦ by
      have hinj := RingHom.injective (IsLocalRing.residue (ZMod 2))
      rw [← map_natCast (IsLocalRing.residue (ZMod 2)), ← map_zero (IsLocalRing.residue (ZMod 2)),
        hinj.eq_iff, CharP.cast_eq_zero_iff (ZMod 2) 2]⟩
    exact ringChar.eq _ 2
  rw [hres, hchar]; norm_num

private def signFirstCoord (N : ℕ) : (Fin (N + 1) → ZMod 2) → ℝ :=
  fun x ↦ if x 0 = 0 then 1 else -1

private lemma signedTotalMass_signFirstCoord (N : ℕ) :
    signedTotalMass (signFirstCoord N) = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [signedTotalMass_eq_sum]
  let flip : (Fin (N + 1) → ZMod 2) ≃ (Fin (N + 1) → ZMod 2) :=
    Equiv.piCongrRight fun i ↦ if i = 0 then Equiv.addLeft (1 : ZMod 2) else Equiv.refl _
  have hneg : ∀ x, signFirstCoord N (flip x) = -signFirstCoord N x := fun x ↦ by
    have h0 : flip x 0 = 1 + x 0 := by simp [flip]
    simp only [signFirstCoord, h0]
    rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx1
    · rw [hx0, add_zero]; simp [h10]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hx1, h11]; simp [h10]
  have hsum : (∑ x, signFirstCoord N (flip x)) = ∑ x, signFirstCoord N x := flip.sum_comp _
  have hsum2 : (∑ x, signFirstCoord N (flip x)) = -∑ x, signFirstCoord N x := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

private lemma tsum_signedL2Norm_signedModIdeal_signFirstCoord (N : ℕ) :
    (∑' I : Ideal (ZMod 2), signedL2Norm (signedModIdeal I (signFirstCoord N))) =
      Real.sqrt 2 ^ (N + 1) := by
  rw [tsum_eq_single (⊥ : Ideal (ZMod 2))]
  · have hbot : signedL2Norm (signedModIdeal (⊥ : Ideal (ZMod 2)) (signFirstCoord N)) =
        signedL2Norm (signFirstCoord N) := by
      let B : Submodule (ZMod 2) (Fin (N + 1) → ZMod 2) := ⊥
      rw [signedModIdeal_def, Submodule.bot_smul]
      let e : (Fin (N + 1) → ZMod 2) ≃ ((Fin (N + 1) → ZMod 2) ⧸ B) :=
        (Submodule.quotEquivOfEqBot B rfl).symm.toEquiv
      have hpush : ∀ q, signedModSubmodule B (signFirstCoord N) q = signFirstCoord N (e.symm q) :=
        fun q ↦ by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective B q
          rw [signedModSubmodule_mkQ_apply, tsum_eq_single (0 : B)]
          · simp; rfl
          · intro b hb; exact absurd (Subtype.ext ((Submodule.mem_bot (ZMod 2)).mp b.2)) hb
      rw [signedL2Norm_def, signedL2Norm_def]; congr 1
      change (∑' q : (Fin (N + 1) → ZMod 2) ⧸ B,
        signedModSubmodule B (signFirstCoord N) q ^ 2) = _
      simp_rw [hpush]; exact e.symm.tsum_eq fun x ↦ (signFirstCoord N x) ^ 2
    rw [hbot, signedL2Norm_def, tsum_fintype]
    have hsq : ∀ x : Fin (N + 1) → ZMod 2, (signFirstCoord N x) ^ 2 = 1 := fun x ↦ by
      dsimp only [signFirstCoord]; split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
  · intro I hI
    have htop : I = ⊤ := by
      by_contra hnt
      have h1 : (1 : ZMod 2) ∉ I := fun h ↦ hnt (Ideal.eq_top_of_isUnit_mem I h isUnit_one)
      exact hI (eq_bot_iff.mpr fun x hx ↦ by
        rcases zmod2_eq_zero_or_one x with rfl | rfl
        · exact Submodule.zero_mem _
        · exact absurd hx h1)
    rw [htop, signedModIdeal_top_eq_zero_of_signedTotalMass_eq_zero
      (signedTotalMass_signFirstCoord N), signedL2Norm_zero]

private lemma sum_iid_bernoulliQuarter_cosetAvgProj_signFirstCoord_ge (N : ℕ) :
    ((3 / 2 : ℝ) ^ (N + 1)) ≤
      ∑' M : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 2),
        (iidMatrixPMF (N + 1) (N + 1) bernoulliQuarterZMod2).toProbDist M *
          signedL1Norm (cosetAvgProj (matrixColSpan M) (signFirstCoord N)) := by
  let S : Finset (Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 2)) :=
    Finset.univ.filter fun M ↦ ∀ j : Fin (N + 1), M 0 j = 0
  have hS_val : ∀ M ∈ S,
      signedL1Norm (cosetAvgProj (matrixColSpan M) (signFirstCoord N)) = (2 : ℝ) ^ (N + 1) := by
    intro M hM
    have hrow0 : ∀ j : Fin (N + 1), M 0 j = 0 := (Finset.mem_filter.mp hM).2
    have hconst : signFirstCoord N ∈ cosetConstSubspace (ZMod 2) (matrixColSpan M) := by
      intro x b; obtain ⟨c, hc⟩ := (mem_matrixColSpan_iff M b.1).mp b.2
      have hb0 : b.1 0 = 0 := by
        rw [← hc, Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hrow0 j, zero_mul]
      simp [signFirstCoord, hb0]
    rw [cosetAvgProj_eq_self_of_mem_cosetConstSubspace hconst, signedL1Norm_eq_sum]
    have habs : ∀ x : Fin (N + 1) → ZMod 2, |signFirstCoord N x| = 1 := fun x ↦ by
      dsimp only [signFirstCoord]; split_ifs <;> norm_num
    simp_rw [habs, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hS_prob : (∑ M ∈ S, (iidMatrixPMF (N + 1) (N + 1) bernoulliQuarterZMod2).toProbDist M) =
      (3 / 4 : ℝ) ^ (N + 1) := by
    have heq : (∑ M ∈ S, (iidMatrixPMF (N + 1) (N + 1) bernoulliQuarterZMod2).toProbDist M) =
        ((iidMatrixPMF (N + 1) (N + 1) bernoulliQuarterZMod2).map
          (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 2) ↦ M 0)).toProbDist 0 := by
      rw [toProbDist_map, signedPushforward_def]; dsimp only; rw [tsum_fintype]
      exact Finset.sum_subtype S (by
        intro M; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ funext h, fun h j ↦ congr_fun h j⟩) _
    have hmap : (iidMatrixPMF (N + 1) (N + 1) bernoulliQuarterZMod2).map
        (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 2) ↦ M 0) =
        iidVecPMF (N + 1) bernoulliQuarterZMod2 := by
      rw [iidMatrixPMF_def, PMF.map_comp, iidVecPMF_succ, PMF.map_bind]
      conv_rhs => rw [← PMF.bind_pure (iidVecPMF (N + 1) bernoulliQuarterZMod2)]
      refine congr_arg (iidVecPMF (N + 1) bernoulliQuarterZMod2).bind (funext fun v ↦ ?_)
      rw [PMF.map_comp, show ((fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 2) ↦ M 0) ∘
        Matrix.of) ∘ Fin.cons v = fun _ ↦ v from funext fun _ ↦ rfl]
      exact pmf_map_const_eq_pure' _ v
    rw [heq, hmap, toProbDist_iidVecPMF]
    have h0 : ∀ i : Fin (N + 1), bernoulliQuarterZMod2.toProbDist ((0 : Fin (N + 1) → ZMod 2) i) =
        3 / 4 := fun _ ↦ bernoulliQuarterZMod2_toProbDist_zero
    simp_rw [h0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [tsum_fintype]
  calc
    (3 / 2 : ℝ) ^ (N + 1) = (3 / 4 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (N + 1) := by
          rw [← mul_pow]; norm_num
    _ = ∑ M ∈ S, (iidMatrixPMF (N + 1) (N + 1) bernoulliQuarterZMod2).toProbDist M *
          (2 : ℝ) ^ (N + 1) := by rw [← Finset.sum_mul, hS_prob]
    _ = ∑ M ∈ S, (iidMatrixPMF (N + 1) (N + 1) bernoulliQuarterZMod2).toProbDist M *
          signedL1Norm (cosetAvgProj (matrixColSpan M) (signFirstCoord N)) :=
          Finset.sum_congr rfl fun M hM ↦ by rw [hS_val M hM]
    _ ≤ ∑ M : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 2),
          (iidMatrixPMF (N + 1) (N + 1) bernoulliQuarterZMod2).toProbDist M *
            signedL1Norm (cosetAvgProj (matrixColSpan M) (signFirstCoord N)) :=
          Finset.sum_le_univ_sum_of_nonneg fun M ↦
            mul_nonneg (PMF.toProbDist_nonneg _ M) (signedL1Norm_nonneg _)

/-- **Source discrepancy counterexample (`Main_File.tex`, `lem:centralinequality`, lines 861–900)**:
over $R = \mathbb{Z}/2\mathbb{Z}$ with i.i.d. $\mathrm{Bernoulli}(1/4)$ entries (satisfying all
standing hypotheses, with $\mathrm{maxEntryBound} = 3/4$), $u = 0$, and $\varepsilon = 1/20$, for
every $C_1, C_2 > 0$ there exist $n \ge 1$ and a zero-total-mass signed measure $\nu$ on
$(\mathbb{Z}/2\mathbb{Z})^n$ whose left-hand side strictly exceeds
$C_1 (1 + \varepsilon)^n \sum_I \|\nu \bmod I\|_2 + C_2 ((1 + \varepsilon) \mathrm{maxBound})^n$. -/
theorem counterexample_centralinequality_unscaled :
    let μ := bernoulliQuarterZMod2
    NotIdealCosetSupported (ZMod 2) μ ∧ NotAffineSubringSupported (ZMod 2) μ ∧
    maxEntryBound (ZMod 2) μ = 3 / 4 ∧
    ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
      ∃ (n : ℕ) (ν : (Fin (n + 1) → ZMod 2) → ℝ),
        signedTotalMass ν = 0 ∧
        C₁ * (1 + (1 / 20 : ℝ)) ^ (n + 1) *
            (∑' I : Ideal (ZMod 2), signedL2Norm (signedModIdeal I ν)) +
          C₂ * ((1 + (1 / 20 : ℝ)) * maxEntryBound (ZMod 2) μ) ^ (n + 1) <
        ∑' M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
          (iidMatrixPMF (n + 1) (n + 1) μ).toProbDist M *
            signedL1Norm (cosetAvgProj (matrixColSpan M) ν) := by
  dsimp only
  refine ⟨bernoulliQuarterZMod2_notIdeal, bernoulliQuarterZMod2_notAffine,
    bernoulliQuarterZMod2_maxEntryBound, fun C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  let r : ℝ := (21 / 20 : ℝ) * Real.sqrt 2 / (3 / 2 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r]; rw [div_lt_one (by norm_num)]
    have hsq : ((21 / 20 : ℝ) * Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have htend : Filter.Tendsto (fun m : ℕ ↦ r ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((C₁ + C₂)⁻¹) (inv_pos.mpr (by linarith))
  have hrN : r ^ (N + 1) < (C₁ + C₂)⁻¹ := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hr_pos _)] at h
  refine ⟨N, signFirstCoord N, signedTotalMass_signFirstCoord N, ?_⟩
  rw [tsum_signedL2Norm_signedModIdeal_signFirstCoord, bernoulliQuarterZMod2_maxEntryBound]
  have h1 : (1 + (1 / 20 : ℝ)) ^ (N + 1) * Real.sqrt 2 ^ (N + 1) =
      ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1) := by rw [← mul_pow]; norm_num
  have h2 : ((1 + (1 / 20 : ℝ)) * (3 / 4 : ℝ)) ^ (N + 1) ≤
      ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1) := by
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have hsq : (3 / 4 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hr_eq : ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1) = r ^ (N + 1) * (3 / 2 : ℝ) ^ (N + 1) := by
    dsimp only [r]; rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
  have hrhs_lt : C₁ * ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1) +
      C₂ * ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1) < (3 / 2 : ℝ) ^ (N + 1) := by
    have hmul : (C₁ + C₂) * r ^ (N + 1) < 1 := by
      have := mul_lt_mul_of_pos_left hrN (show 0 < C₁ + C₂ by linarith)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    calc
      C₁ * ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1) +
          C₂ * ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1)
          = ((C₁ + C₂) * r ^ (N + 1)) * (3 / 2 : ℝ) ^ (N + 1) := by rw [hr_eq]; ring
      _ < 1 * (3 / 2 : ℝ) ^ (N + 1) := mul_lt_mul_of_pos_right hmul (by positivity)
      _ = (3 / 2 : ℝ) ^ (N + 1) := one_mul _
  have hrhs_le : C₁ * (1 + (1 / 20 : ℝ)) ^ (N + 1) * Real.sqrt 2 ^ (N + 1) +
      C₂ * ((1 + (1 / 20 : ℝ)) * (3 / 4 : ℝ)) ^ (N + 1) ≤
      C₁ * ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1) +
        C₂ * ((21 / 20 : ℝ) * Real.sqrt 2) ^ (N + 1) := by
    rw [mul_assoc, h1]; exact add_le_add_right (mul_le_mul_of_nonneg_left h2 hC₂.le) _
  exact (hrhs_le.trans_lt hrhs_lt).trans_le
    (sum_iid_bernoulliQuarter_cosetAvgProj_signFirstCoord_ge N)

end Counterexamples

end Papers.arxiv_2601_10821
