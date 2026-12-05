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

public import Papers.arxiv_2601_10821.ColumnSwapping
public import Papers.arxiv_2601_10821.SawinWood

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Universality for Random Matrices over Finite Local Rings

This module formalizes the Lindeberg column-replacement telescoping argument for arbitrary right
$SL_m(R)$-invariant functions (`Main_File.tex` §1.1.1 & §2.2.1) and deduces the main universality
theorem (`thm:firsttheorem:estimate`, Parts (A), (B), and (C)) together with its Sawin--Wood
cokernel and determinant corollaries. Counterexamples and intended-domain non-vacuity witnesses
live in `Papers.arxiv_2601_10821.UniversalityExamples`.

## Main declarations

- `hybridColSet`, `hybridColMatrixPMF`, `pmfTvDist_triangle_of_pmf`,
  `abs_toProbDist_sub_le_pmfTvDist`: hybrid column-replacement matrix distributions and general
  total-variation bounds without codomain finiteness restrictions.
- `pmfTvDist_hybridColMatrixPMF_succ_le`, `pmfTvDist_slInvariant_le_of_minNonzeroEntryProb`,
  `pmfTvDist_slInvariant_le`, `pmfTvDist_slInvariant_toNat_le`,
  `tendsto_pmfTvDist_slInvariant_zero`: quantitative and asymptotic Lindeberg universality for
  arbitrary right $SL_m(R)$-invariant maps.
- `pmfTvDist_matrixCokerClass_le_of_minNonzeroEntryProb`, `pmfTvDist_matrixCokerClass_le`,
  `tendsto_pmfTvDist_matrixCokerClass_zero`, `tvDist_toMeasure_matrixCokerClass_le`,
  `tendsto_tvDist_toMeasure_matrixCokerClass_zero`: cokernel universality (Part (A)).
- `pmfTvDist_matrixCokerClass_det_le_of_minNonzeroEntryProb`, `pmfTvDist_matrixCokerClass_det_le`,
  `tendsto_pmfTvDist_matrixCokerClass_det_zero`,
  `tendsto_tvDist_toMeasure_matrixCokerClass_det_zero`: joint $(\mathrm{coker}, \det)$ universality
  for square matrices (Part (B)).
- `pmfTvDist_matrixColSpan_le`, `tendsto_pmfTvDist_matrixColSpan_zero`,
  `pmfTvDist_matrixColSpan_det_le`, `tendsto_pmfTvDist_matrixColSpan_det_zero`: column-span and
  joint $(\mathrm{span}, \det)$ universality (Part (C)).
- `tendsto_iidMatrix_coker_prob`, `pmfTvDist_det_le`, `tendsto_pmfTvDist_det_zero`,
  `tendsto_iidMatrix_det_prob_sub_haar`: Sawin--Wood cokernel convergence and determinant
  universality corollaries.

## Source correspondence

- `Main_File.tex` (§1.1.1, lines 168–249; §2.2.1, lines 608–708):
  - `thm:firsttheorem:estimate` (A): `pmfTvDist_matrixCokerClass_le_of_minNonzeroEntryProb`,
    `pmfTvDist_matrixCokerClass_le`, `tendsto_pmfTvDist_matrixCokerClass_zero`,
    `tvDist_toMeasure_matrixCokerClass_le`, `tendsto_tvDist_toMeasure_matrixCokerClass_zero`.
  - `thm:firsttheorem:estimate` (B): `pmfTvDist_matrixCokerClass_det_le_of_minNonzeroEntryProb`,
    `pmfTvDist_matrixCokerClass_det_le`, `tendsto_pmfTvDist_matrixCokerClass_det_zero`,
    `tendsto_tvDist_toMeasure_matrixCokerClass_det_zero`.
  - `thm:firsttheorem:estimate` (C) & Finer invariants: `pmfTvDist_slInvariant_le`,
    `pmfTvDist_matrixColSpan_le`, `tendsto_pmfTvDist_matrixColSpan_zero`,
    `pmfTvDist_matrixColSpan_det_le`, `tendsto_pmfTvDist_matrixColSpan_det_zero`.
  - First Corollary (lines 228–231): `tendsto_iidMatrix_coker_prob`.
  - Second Corollary (lines 234–236): `pmfTvDist_det_le`, `tendsto_pmfTvDist_det_zero`,
    `tendsto_iidMatrix_det_prob_sub_haar`.
  - Rate of convergence & Lindeberg replacement (lines 238–249, 608–707):
    `hybridColMatrixPMF`, `pmfTvDist_slInvariant_le_of_minNonzeroEntryProb`.

## Formalization notes

- `Main_File.tex` (lines 188–190, 436–438, 1503–1505): `NotSubringCosetSupported` is not invariant
  under multiplication by units and does not suffice for `thm:qualtheorem` or `thm:quantheorem`;
  see `Papers/arxiv_2601_10821/README.md` and
  `counterexample_notSubringCosetSupported_insufficient` in `UniversalityExamples.lean`.
- `Main_File.tex` (line 685): the second occurrence of $\det(\mathcal{M}_{n,n})$ in the finer
  invariants bullet is a typographical slip for $\det(\mathcal{U}_{n,n})$ (matching line 214);
  `pmfTvDist_matrixColSpan_det_le` and `tendsto_pmfTvDist_matrixColSpan_det_zero` formalize the
  intended comparison between $(\mathrm{span}(\mathcal{M}_{n,n}), \det(\mathcal{M}_{n,n}))$ and
  $(\mathrm{span}(\mathcal{U}_{n,n}), \det(\mathcal{U}_{n,n}))$.
-/

public section

open scoped BigOperators ENNReal Matrix

universe u v

namespace Papers.arxiv_2601_10821

/-! ### 1. Lindeberg column-replacement telescoping for right $SL_m(R)$-invariants -/

section LindebergTelescoping

/-- Total-variation triangle inequality for arbitrary probability mass functions on any type `X`
(without requiring `Finite X`). -/
theorem pmfTvDist_triangle_of_pmf {X : Type*} (P Q R : PMF X) :
    pmfTvDist P R ≤ pmfTvDist P Q + pmfTvDist Q R := by
  have hsum (A B : PMF X) : Summable fun x : X ↦ |A.toProbDist x - B.toProbDist x| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
      ((summable_toProbDist A).add (summable_toProbDist B))
    calc
      |A.toProbDist x - B.toProbDist x| ≤ |A.toProbDist x| + |B.toProbDist x| := abs_sub _ _
      _ = A.toProbDist x + B.toProbDist x := by
            rw [abs_of_nonneg (A.toProbDist_nonneg x), abs_of_nonneg (B.toProbDist_nonneg x)]
  rw [pmfTvDist_apply, pmfTvDist_apply, pmfTvDist_apply, ← (hsum P Q).tsum_add (hsum Q R)]
  refine (hsum P R).tsum_le_tsum (fun x ↦ ?_) ((hsum P Q).add (hsum Q R))
  exact abs_sub_le (P.toProbDist x) (Q.toProbDist x) (R.toProbDist x)

/-- Pointwise probability difference is bounded above by discrete total variation distance. -/
theorem abs_toProbDist_sub_le_pmfTvDist {X : Type*} (P Q : PMF X) (x : X) :
    |P.toProbDist x - Q.toProbDist x| ≤ pmfTvDist P Q := by
  have hsum : Summable fun y : X ↦ |P.toProbDist y - Q.toProbDist y| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
      ((summable_toProbDist P).add (summable_toProbDist Q))
    calc
      |P.toProbDist y - Q.toProbDist y| ≤ |P.toProbDist y| + |Q.toProbDist y| := abs_sub _ _
      _ = P.toProbDist y + Q.toProbDist y := by
            rw [abs_of_nonneg (P.toProbDist_nonneg y), abs_of_nonneg (Q.toProbDist_nonneg y)]
  exact hsum.le_tsum x fun _ _ ↦ abs_nonneg _

/-- Entry index set of the first `r` columns in `Fin n × Fin m`. -/
def hybridColSet (n m r : ℕ) : Set (Fin n × Fin m) :=
  {p | p.2.val < r}

lemma hybridColSet_def (n m r : ℕ) : hybridColSet n m r = {p : Fin n × Fin m | p.2.val < r} := by
  rfl

@[simp, grind =]
lemma mem_hybridColSet_iff {n m r : ℕ} {p : Fin n × Fin m} :
    p ∈ hybridColSet n m r ↔ p.2.val < r := by
  rfl

/-- Hybrid random matrix distribution whose columns `j < r` are i.i.d. uniform on `R` and whose
remaining columns `j ≥ r` are i.i.d. with law `μ`. -/
noncomputable def hybridColMatrixPMF {R : Type*} [Nonempty R] [Finite R] (n m : ℕ) (μ : PMF R)
    (r : ℕ) : PMF (Matrix (Fin n) (Fin m) R) :=
  mixedEntryMatrixPMF μ (hybridColSet n m r)

lemma hybridColMatrixPMF_def {R : Type*} [Nonempty R] [Finite R] (n m : ℕ) (μ : PMF R) (r : ℕ) :
    hybridColMatrixPMF n m μ r = mixedEntryMatrixPMF μ (hybridColSet n m r) := by
  rfl

@[simp]
lemma hybridColMatrixPMF_zero {R : Type*} [Nonempty R] [Finite R] (n m : ℕ) (μ : PMF R) :
    hybridColMatrixPMF n m μ 0 = iidMatrixPMF n m μ := by
  have h : hybridColSet n m 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
    Nat.not_lt_zero p.2.val hp
  rw [hybridColMatrixPMF_def, h, mixedEntryMatrixPMF_empty]

lemma hybridColMatrixPMF_eq_haar {R : Type*} [Nonempty R] [Finite R] (n m : ℕ) (μ : PMF R)
    {r : ℕ} (hmr : m ≤ r) :
    hybridColMatrixPMF n m μ r = haarMatrixPMF R n m := by
  have h : hybridColSet n m r = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p ↦ lt_of_lt_of_le p.2.isLt hmr
  rw [hybridColMatrixPMF_def, h, mixedEntryMatrixPMF_univ]

private def colPermEquiv {k : ℕ} (j : Fin (k + 1)) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun := Fin.lastCases j j.succAbove
  invFun := Fin.succAboveCases j (Fin.last k) Fin.castSucc
  left_inv x := by
    refine Fin.lastCases ?_ (fun a ↦ ?_) x
    · simp
    · simp
  right_inv b := by
    refine Fin.succAboveCases j ?_ (fun a ↦ ?_) b
    · simp
    · simp

private lemma colPermEquiv_last {k : ℕ} (j : Fin (k + 1)) :
    colPermEquiv j (Fin.last k) = j := by
  simp [colPermEquiv]

private lemma colPermEquiv_castSucc {k : ℕ} (j : Fin (k + 1)) (a : Fin k) :
    colPermEquiv j a.castSucc = j.succAbove a := by
  simp [colPermEquiv]

private lemma colPermEquiv_symm_self {k : ℕ} (j : Fin (k + 1)) :
    (colPermEquiv j).symm j = Fin.last k := by
  simp [colPermEquiv]

private lemma colPermEquiv_symm_succAbove {k : ℕ} (j : Fin (k + 1)) (a : Fin k) :
    (colPermEquiv j).symm (j.succAbove a) = a.castSucc := by
  simp [colPermEquiv]

private def permColEquiv {R : Type*} {n k : ℕ} (j : Fin (k + 1)) :
    Matrix (Fin n) (Fin (k + 1)) R ≃ Matrix (Fin n) (Fin (k + 1)) R where
  toFun A := Matrix.of fun i b ↦ A i ((colPermEquiv j).symm b)
  invFun A := Matrix.of fun i b ↦ A i (colPermEquiv j b)
  left_inv A := by ext i b; simp
  right_inv A := by ext i b; simp

private def insertColShearSL {R : Type*} [CommRing R] {k : ℕ} (j : Fin (k + 1))
    (c : Fin k → R) : Matrix.SpecialLinearGroup (Fin (k + 1)) R :=
  let w : Fin (k + 1) → R := Fin.succAboveCases j (1 : R) c
  ⟨(1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateCol j w, by
    have hsum : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateCol j w =
        (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateCol j
          (fun a ↦ ∑ b : Fin (k + 1), w b • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) a b) := by
      ext a b
      by_cases hb : b = j
      · subst hb; simp [Matrix.one_apply, smul_eq_mul]
      · simp [Matrix.updateCol_ne hb]
    rw [hsum, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]
    simp [w]⟩

private lemma permColEquiv_appendCol_add_mulVec_eq_mul_sl {R : Type*} [CommRing R] {n k : ℕ}
    (j : Fin (k + 1)) (M : Matrix (Fin n) (Fin k) R) (v : Fin n → R) (c : Fin k → R) :
    permColEquiv j (appendCol M (v + M *ᵥ c)) =
      permColEquiv j (appendCol M v) * (insertColShearSL j c : Matrix _ _ R) := by
  ext i b
  rw [Matrix.mul_apply]
  refine Fin.succAboveCases j ?_ (fun a ↦ ?_) b
  · rw [Fin.sum_univ_succAbove _ j]
    simp only [permColEquiv, Equiv.coe_fn_mk, Matrix.of_apply, colPermEquiv_symm_self,
      colPermEquiv_symm_succAbove, appendCol_last, appendCol_castSucc, insertColShearSL,
      Matrix.updateCol_self, Pi.add_apply, Matrix.mulVec, dotProduct]
    simp
  · have hne : j.succAbove a ≠ j := Fin.succAbove_ne j a
    rw [Finset.sum_eq_single (j.succAbove a)]
    · simp [permColEquiv, insertColShearSL, colPermEquiv_symm_succAbove]
    · intro x _ hx
      simp [insertColShearSL, hne, hx]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma pmfAppendCol_mixedEntry_map_permColEquiv {R : Type*} [Nonempty R] [Finite R]
    {n k : ℕ} (μ : PMF R) (r : ℕ) (hr : r < k + 1) :
    let j : Fin (k + 1) := ⟨r, hr⟩
    let U' : Set (Fin n × Fin k) := {p | (j.succAbove p.2).val < r}
    (pmfAppendCol (mixedEntryMatrixPMF μ U') (iidVecPMF n μ)).map (permColEquiv j) =
      hybridColMatrixPMF n (k + 1) μ r ∧
    (pmfAppendCol (mixedEntryMatrixPMF μ U') (uniformOfFinite (Fin n → R))).map
      (permColEquiv j) = hybridColMatrixPMF n (k + 1) μ (r + 1) := by
  classical
  intro j U'
  have hmap (V : PMF (Fin n → R)) (ν : PMF R) (hV : V = iidVecPMF n ν) (t : ℕ)
      (ht : ∀ a : Fin k, ((j.succAbove a).val < r ↔ (j.succAbove a).val < t))
      (hj : ν = if r < t then uniformOfFinite R else μ) :
      (pmfAppendCol (mixedEntryMatrixPMF μ U') V).map (permColEquiv j) =
        hybridColMatrixPMF n (k + 1) μ t := by
    ext A
    have heq := pmf_map_of_injective_apply (pmfAppendCol (mixedEntryMatrixPMF μ U') V)
      (permColEquiv j).injective ((permColEquiv j).symm A)
    rw [(permColEquiv j).apply_symm_apply] at heq
    rw [heq, pmfAppendCol_apply, hV, iidVecPMF_apply, mixedEntryMatrixPMF_apply,
      hybridColMatrixPMF_def, mixedEntryMatrixPMF_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_univ_succAbove _ j, mul_comm]
    congr 1
    · simp only [permColEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, colPermEquiv_last,
        mem_hybridColSet_iff, hj]
      change (if r < t then uniformOfFinite R else μ) (A i j) =
        if r < t then (Nat.card R : ℝ≥0∞)⁻¹ else μ (A i j)
      split_ifs <;> simp [uniformOfFinite_apply]
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp only [permColEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, colPermEquiv_castSucc,
        U', Set.mem_ofPred_eq, mem_hybridColSet_iff, ht a]
  have hne (a : Fin k) : (j.succAbove a).val ≠ r := fun h ↦
    Fin.succAbove_ne j a (Fin.ext h)
  refine ⟨hmap (iidVecPMF n μ) μ rfl r (fun _ ↦ Iff.rfl) (by simp),
    hmap (uniformOfFinite (Fin n → R)) (uniformOfFinite R) (uniformOfFinite_pi_eq_iidVecPMF R n)
      (r + 1) (fun a ↦ by have := hne a; omega) (by simp)⟩

/-- Single-step Lindeberg column-replacement bound for any right $SL_{k+1}(R)$-invariant map `F`. -/
theorem pmfTvDist_hybridColMatrixPMF_succ_le {R : Type u} {α : Type v} [CommRing R] [Finite R]
    {n k : ℕ} (μ : PMF R) {r : ℕ} (hr : r < k + 1)
    {F : Matrix (Fin n) (Fin (k + 1)) R → α}
    (hF : ∀ A (s : Matrix.SpecialLinearGroup (Fin (k + 1)) R),
      F (A * (s : Matrix (Fin (k + 1)) (Fin (k + 1)) R)) = F A) :
    let j : Fin (k + 1) := ⟨r, hr⟩
    let U' : Set (Fin n × Fin k) := {p | (j.succAbove p.2).val < r}
    pmfTvDist ((hybridColMatrixPMF n (k + 1) μ r).map F)
      ((hybridColMatrixPMF n (k + 1) μ (r + 1)).map F) ≤
      ∑' M : Matrix (Fin n) (Fin k) R,
        (mixedEntryMatrixPMF μ U').toProbDist M *
          pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF n μ))
            (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin n → R))) := by
  intro j U'
  obtain ⟨h1, h2⟩ := pmfAppendCol_mixedEntry_map_permColEquiv (n := n) μ r hr
  rw [← h1, ← h2, PMF.map_comp, PMF.map_comp]
  refine pmfTvDist_pmfAppendCol_map_le (mixedEntryMatrixPMF μ U') (iidVecPMF n μ)
    (uniformOfFinite (Fin n → R)) (F := F ∘ permColEquiv j) fun M v b ↦ ?_
  obtain ⟨c, hc⟩ := (mem_matrixColSpan_iff M b.1).mp b.2
  change F (permColEquiv j (appendCol M (v + b.1))) = F (permColEquiv j (appendCol M v))
  rw [← hc, permColEquiv_appendCol_add_mulVec_eq_mul_sl, hF]

private lemma iidMatrixPMF_zero_cols_eq_haar {R : Type*} [Nonempty R] [Finite R] (n : ℕ)
    (μ : PMF R) : iidMatrixPMF n 0 μ = haarMatrixPMF R n 0 := by
  ext A; simp

private lemma nat_mul_pow_le_of_lt_one {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) (n : ℕ) :
    (n : ℝ) * q ^ n ≤ (q⁻¹ - 1)⁻¹ := by
  have hδ : 0 < q⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hq_pos).mpr hq_lt)
  have hbern : 1 + (n : ℝ) * (q⁻¹ - 1) ≤ (1 + (q⁻¹ - 1)) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have hpow : (1 + (q⁻¹ - 1)) ^ n = (q ^ n)⁻¹ := by
    rw [add_sub_cancel, inv_pow]
  rw [hpow] at hbern
  have hmul : (1 + (n : ℝ) * (q⁻¹ - 1)) * q ^ n ≤ 1 := by
    calc
      (1 + (n : ℝ) * (q⁻¹ - 1)) * q ^ n ≤ (q ^ n)⁻¹ * q ^ n :=
        mul_le_mul_of_nonneg_right hbern (pow_nonneg hq_pos.le n)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero n hq_pos.ne')
  have hle : (n : ℝ) * q ^ n * (q⁻¹ - 1) ≤ 1 := by
    have hq_nn : 0 ≤ q ^ n := pow_nonneg hq_pos.le n
    nlinarith
  calc
    (n : ℝ) * q ^ n = (n : ℝ) * q ^ n * (q⁻¹ - 1) * (q⁻¹ - 1)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one]
    _ ≤ 1 * (q⁻¹ - 1)⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hδ.le)
    _ = (q⁻¹ - 1)⁻¹ := one_mul _

private lemma pmfTvDist_hybridColMatrixPMF_telescope {R : Type u} {α : Type v} [CommRing R]
    [Finite R] {n m : ℕ} (μ : PMF R) (F : Matrix (Fin n) (Fin m) R → α) {B : ℝ}
    (hstep : ∀ r : ℕ, r < m →
      pmfTvDist ((hybridColMatrixPMF n m μ r).map F)
        ((hybridColMatrixPMF n m μ (r + 1)).map F) ≤ B) :
    ∀ r ≤ m, pmfTvDist ((iidMatrixPMF n m μ).map F) ((hybridColMatrixPMF n m μ r).map F) ≤
      (r : ℝ) * B := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
      intro hr
      have htri := pmfTvDist_triangle_of_pmf ((iidMatrixPMF n m μ).map F)
        ((hybridColMatrixPMF n m μ r).map F) ((hybridColMatrixPMF n m μ (r + 1)).map F)
      have h1 := ih (Nat.le_of_succ_le hr)
      have h2 := hstep r hr
      push_cast
      linarith

private lemma tendsto_zero_of_exp_bound_all_gt {R : Type u} [CommRing R] [IsLocalRing R]
    [Finite R] {μ : PMF R} (hI : NotIdealCosetSupported R μ) {f : ℕ → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n)
    (hf_le : ∀ θ : ℝ, maxL2LinfBound R μ < θ → ∃ C > 0, ∀ n : ℕ, f n ≤ C * θ ^ n) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  let θ : ℝ := (maxL2LinfBound R μ + 1) / 2
  have hlt1 : maxL2LinfBound R μ < 1 := maxL2LinfBound_lt_one hI
  have hθ_gt : maxL2LinfBound R μ < θ := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := (maxL2LinfBound_pos R μ).trans hθ_gt
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  obtain ⟨C, _, hC⟩ := hf_le θ hθ_gt
  refine squeeze_zero hf_nn hC ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1).const_mul C

/-- **General right $SL_m(R)$-invariant Lindeberg universality (`Main_File.tex`, §2.2.1,
lines 663–707)**, uniform in `μ` (via `α₀ ≤ minNonzeroEntryProb μ` and `maxL2LinfBound R μ ≤ θ₀`)
and in the right $SL_m(R)$-invariant function `F`. -/
theorem pmfTvDist_slInvariant_le_of_minNonzeroEntryProb (R : Type u) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℤ) {θ₀ θ α₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < θ) (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroEntryProb μ → maxL2LinfBound R μ ≤ θ₀ →
      ∀ (n m : ℕ), (m : ℤ) = (n : ℤ) + u →
        ∀ {α : Type v} (F : Matrix (Fin n) (Fin m) R → α),
          (∀ A (s : Matrix.SpecialLinearGroup (Fin m) R),
            F (A * (s : Matrix (Fin m) (Fin m) R)) = F A) →
          pmfTvDist ((iidMatrixPMF n m μ).map F) ((haarMatrixPMF R n m).map F) ≤ C * θ ^ n := by
  let θ₁ : ℝ := (θ₀ + θ) / 2
  have hθ₀_lt₁ : θ₀ < θ₁ := by dsimp only [θ₁]; linarith
  have hθ₁_pos : 0 < θ₁ := hθ₀_pos.trans hθ₀_lt₁
  have hθ₁_lt : θ₁ < θ := by dsimp only [θ₁]; linarith
  have hθ_pos : 0 < θ := hθ₁_pos.trans hθ₁_lt
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    columnSwapping_quant_mixed_of_minNonzeroEntryProb R (u - 1) hθ₀_pos hθ₀_lt₁ hα₀
  let q : ℝ := θ₁ / θ
  have hq_pos : 0 < q := div_pos hθ₁_pos hθ_pos
  have hq_lt : q < 1 := (div_lt_one hθ_pos).mpr hθ₁_lt
  have hδ_pos : 0 < q⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hq_pos).mpr hq_lt)
  let C_abs : ℝ := (q⁻¹ - 1)⁻¹ + (u.natAbs : ℝ)
  have hC_abs_pos : 0 < C_abs := by dsimp only [C_abs]; positivity
  refine ⟨C₁ * C_abs, mul_pos hC₁_pos hC_abs_pos,
    fun μ hI hB hα hθ₀ n m hmn α F hF ↦ ?_⟩
  cases m with
  | zero =>
      rw [iidMatrixPMF_zero_cols_eq_haar, pmfTvDist_self]
      positivity
  | succ k =>
      have hkn : (k : ℤ) = (n : ℤ) + (u - 1) := by omega
      have htele := pmfTvDist_hybridColMatrixPMF_telescope (n := n) (m := k + 1) μ F
        (B := C₁ * θ₁ ^ n) (fun r hr ↦ by
          exact (pmfTvDist_hybridColMatrixPMF_succ_le μ hr hF).trans
            (hC₁ μ hI hB hα hθ₀ n k hkn _)) (k + 1) le_rfl
      rw [hybridColMatrixPMF_eq_haar n (k + 1) μ le_rfl] at htele
      have hm_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) + (u.natAbs : ℝ) := by
        have hz : ((k + 1 : ℕ) : ℤ) ≤ (n : ℤ) + (u.natAbs : ℤ) := by omega
        exact_mod_cast hz
      have hq_pow : θ₁ ^ n = q ^ n * θ ^ n := by
        have hqθ : q * θ = θ₁ := div_mul_cancel₀ θ₁ hθ_pos.ne'
        rw [← mul_pow, hqθ]
      have hmq : ((k + 1 : ℕ) : ℝ) * q ^ n ≤ C_abs := by
        calc
          ((k + 1 : ℕ) : ℝ) * q ^ n ≤ ((n : ℝ) + (u.natAbs : ℝ)) * q ^ n :=
            mul_le_mul_of_nonneg_right hm_le (pow_nonneg hq_pos.le n)
          _ = (n : ℝ) * q ^ n + (u.natAbs : ℝ) * q ^ n := add_mul _ _ _
          _ ≤ (q⁻¹ - 1)⁻¹ + (u.natAbs : ℝ) * 1 := add_le_add
                (nat_mul_pow_le_of_lt_one hq_pos hq_lt n)
                (mul_le_mul_of_nonneg_left (pow_le_one₀ hq_pos.le hq_lt.le) (Nat.cast_nonneg _))
          _ = C_abs := by dsimp only [C_abs]; ring
      calc
        pmfTvDist ((iidMatrixPMF n (k + 1) μ).map F) ((haarMatrixPMF R n (k + 1)).map F)
            ≤ ((k + 1 : ℕ) : ℝ) * (C₁ * θ₁ ^ n) := htele
        _ = C₁ * (((k + 1 : ℕ) : ℝ) * q ^ n) * θ ^ n := by rw [hq_pow]; ring
        _ ≤ C₁ * C_abs * θ ^ n := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmq hC₁_pos.le) (pow_nonneg hθ_pos.le n)

/-- `Int.toNat ((n : ℤ) + u)` form of `pmfTvDist_slInvariant_le_of_minNonzeroEntryProb`, valid for
all `n : ℕ` (including when `(n : ℤ) + u ≤ 0`). -/
theorem pmfTvDist_slInvariant_toNat_le_of_minNonzeroEntryProb (R : Type u) [CommRing R]
    [IsLocalRing R] [Finite R] (u : ℤ) {θ₀ θ α₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < θ)
    (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroEntryProb μ → maxL2LinfBound R μ ≤ θ₀ →
      ∀ (n : ℕ) {α : Type v} (F : Matrix (Fin n) (Fin (Int.toNat ((n : ℤ) + u))) R → α),
        (∀ A (s : Matrix.SpecialLinearGroup (Fin (Int.toNat ((n : ℤ) + u))) R),
          F (A * (s : Matrix _ _ R)) = F A) →
        pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map F)
          ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map F) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ :=
    pmfTvDist_slInvariant_le_of_minNonzeroEntryProb.{u, v} R u hθ₀_pos hθ₀_lt hα₀
  have hθ_pos : 0 < θ := hθ₀_pos.trans hθ₀_lt
  refine ⟨C, hC_pos, fun μ hI hB hα hθ₀ n α F hF ↦ ?_⟩
  by_cases hnu : 0 ≤ (n : ℤ) + u
  · exact hC μ hI hB hα hθ₀ n (Int.toNat ((n : ℤ) + u)) (Int.toNat_of_nonneg hnu) F hF
  · have hzero : Int.toNat ((n : ℤ) + u) = 0 := Int.toNat_eq_zero.mpr (le_of_not_ge hnu)
    have hpmf : iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ =
        haarMatrixPMF R n (Int.toNat ((n : ℤ) + u)) := by
      ext A
      simp only [iidMatrixPMF_apply, haarMatrixPMF_apply, hzero, mul_zero, pow_zero]
      exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ Fin.elim0 (hzero ▸ j)
    rw [hpmf, pmfTvDist_self]
    positivity

/-- Fixed-`μ` quantitative Lindeberg universality for arbitrary right $SL_m(R)$-invariant maps
with `(m : ℤ) = (n : ℤ) + u`. -/
theorem pmfTvDist_slInvariant_le {R : Type u} [CommRing R] [IsLocalRing R] [Finite R]
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ (n m : ℕ), (m : ℤ) = (n : ℤ) + u →
      ∀ {α : Type v} (F : Matrix (Fin n) (Fin m) R → α),
        (∀ A (s : Matrix.SpecialLinearGroup (Fin m) R),
          F (A * (s : Matrix (Fin m) (Fin m) R)) = F A) →
        pmfTvDist ((iidMatrixPMF n m μ).map F) ((haarMatrixPMF R n m).map F) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_slInvariant_le_of_minNonzeroEntryProb.{u, v} R u
    (maxL2LinfBound_pos R μ) hθ (minNonzeroEntryProb_pos μ)
  exact ⟨C, hC_pos, fun n m hmn α F hF ↦ hC μ hI hB le_rfl le_rfl n m hmn F hF⟩

/-- Fixed-`μ` quantitative Lindeberg universality for `n × Int.toNat ((n : ℤ) + u)` matrices. -/
theorem pmfTvDist_slInvariant_toNat_le {R : Type u} [CommRing R] [IsLocalRing R] [Finite R]
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ (n : ℕ) {α : Type v}
      (F : Matrix (Fin n) (Fin (Int.toNat ((n : ℤ) + u))) R → α),
      (∀ A (s : Matrix.SpecialLinearGroup (Fin (Int.toNat ((n : ℤ) + u))) R),
        F (A * (s : Matrix _ _ R)) = F A) →
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map F)
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map F) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_slInvariant_toNat_le_of_minNonzeroEntryProb.{u, v} R u
    (maxL2LinfBound_pos R μ) hθ (minNonzeroEntryProb_pos μ)
  exact ⟨C, hC_pos, fun n α F hF ↦ hC μ hI hB le_rfl le_rfl n F hF⟩

/-- Asymptotic convergence to `0` of total variation distance for any family of right
$SL$-invariant maps on $n \times (n + u)$ matrices. -/
theorem tendsto_pmfTvDist_slInvariant_zero {R : Type u} [CommRing R] [IsLocalRing R] [Finite R]
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ)
    (u : ℤ) {α : ℕ → Type v}
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin (Int.toNat ((n : ℤ) + u))) R → α n)
    (hF : ∀ (n : ℕ) A (s : Matrix.SpecialLinearGroup (Fin (Int.toNat ((n : ℤ) + u))) R),
      F n (A * (s : Matrix _ _ R)) = F n A) :
    Filter.Tendsto (fun n : ℕ ↦
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map (F n))
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map (F n)))
      Filter.atTop (nhds 0) :=
  tendsto_zero_of_exp_bound_all_gt hI (fun _ ↦ pmfTvDist_nonneg _ _) fun _ hθ ↦ by
    obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_slInvariant_toNat_le.{u, v} hI hB u hθ
    exact ⟨C, hC_pos, fun n ↦ hC n (F n) (hF n)⟩

end LindebergTelescoping

/-! ### 2. Main universality theorem (`thm:firsttheorem:estimate`) and corollaries -/

section MainUniversalityUniform

/-- **Main Universality Theorem, Part (A), uniform quantitative form
(`thm:firsttheorem:estimate`, `Main_File.tex` lines 199–207, 223–224, 690–707)**:
exponential total-variation convergence of `matrixCokerClass` for $n \times (n + u)$ matrices,
with constant `C > 0` depending only on `R`, `u`, `θ₀`, `θ`, and `α₀ ≤ minNonzeroEntryProb μ`. -/
theorem pmfTvDist_matrixCokerClass_le_of_minNonzeroEntryProb (R : Type u) [CommRing R]
    [IsLocalRing R] [Finite R] (u : ℤ) {θ₀ θ α₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < θ)
    (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroEntryProb μ → maxL2LinfBound R μ ≤ θ₀ → ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass)
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixCokerClass) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ :=
    pmfTvDist_slInvariant_toNat_le_of_minNonzeroEntryProb.{u, u} R u hθ₀_pos hθ₀_lt hα₀
  exact ⟨C, hC_pos, fun μ hI hB hα hθ₀ n ↦
    hC μ hI hB hα hθ₀ n matrixCokerClass fun A s ↦ matrixCokerClass_mul_sl A s⟩

/-- **Main Universality Theorem, Part (B), uniform quantitative form
(`thm:firsttheorem:estimate`, `Main_File.tex` lines 208–216, 223–224)**:
joint $(\mathrm{coker}, \det)$ total-variation bound $O(\theta^n)$ for square $n \times n$
matrices, uniform in `μ` via `α₀ ≤ minNonzeroEntryProb μ` and `maxL2LinfBound R μ ≤ θ₀`. -/
theorem pmfTvDist_matrixCokerClass_det_le_of_minNonzeroEntryProb (R : Type u) [CommRing R]
    [IsLocalRing R] [Finite R] {θ₀ θ α₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < θ)
    (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ (μ : PMF R), NotIdealCosetSupported R μ → NotAffineSubringSupported R μ →
      α₀ ≤ minNonzeroEntryProb μ → maxL2LinfBound R μ ≤ θ₀ → ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n n μ).map fun M ↦ (matrixCokerClass M, M.det))
        ((haarMatrixPMF R n n).map fun M ↦ (matrixCokerClass M, M.det)) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ :=
    pmfTvDist_slInvariant_le_of_minNonzeroEntryProb.{u, u} R 0 hθ₀_pos hθ₀_lt hα₀
  exact ⟨C, hC_pos, fun μ hI hB hα hθ₀ n ↦
    hC μ hI hB hα hθ₀ n n (add_zero _).symm (fun M ↦ (matrixCokerClass M, M.det)) fun A s ↦ by
      simp [matrixCokerClass_mul_sl]⟩

end MainUniversalityUniform

/-- Discrete measurable space on the countable set `FinModIsoClass R` of isomorphism classes of
finitely generated $R$-modules. -/
instance instMeasurableSpaceFinModIsoClass {R : Type u} [CommRing R] :
    MeasurableSpace (FinModIsoClass R) := ⊤

/-- Singletons in `FinModIsoClass R` are measurable under the discrete measurable space. -/
instance instMeasurableSingletonClassFinModIsoClass {R : Type u} [CommRing R] :
    MeasurableSingletonClass (FinModIsoClass R) :=
  ⟨fun _ ↦ trivial⟩

section MainUniversality

variable {R : Type u} [CommRing R] [IsLocalRing R] [Finite R]

/-- **Main Universality Theorem, Part (A), quantitative form (`thm:firsttheorem:estimate`)**:
for any $u \in \mathbb{Z}$ and $\theta > \mathrm{maxL2LinfBound}(R, \mu)$, the cokernel
total-variation distance decays as $O(\theta^n)$. -/
theorem pmfTvDist_matrixCokerClass_le {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass)
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixCokerClass) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_slInvariant_toNat_le.{u, u} hI hB u hθ
  exact ⟨C, hC_pos, fun n ↦ hC n matrixCokerClass fun A s ↦ matrixCokerClass_mul_sl A s⟩

/-- **Main Universality Theorem, Part (A), asymptotic form (`thm:firsttheorem:estimate`)**:
for any $u \in \mathbb{Z}$, the total-variation distance between the cokernels of
$\mathcal{M}_{n, n+u}$ and $\mathcal{U}_{n, n+u}$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_pmfTvDist_matrixCokerClass_zero {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass)
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixCokerClass))
      Filter.atTop (nhds 0) :=
  tendsto_pmfTvDist_slInvariant_zero hI hB u (fun _ ↦ matrixCokerClass)
    fun _ A s ↦ matrixCokerClass_mul_sl A s

/-- `MeasureTheory.tvDist` bridge for quantitative cokernel universality. -/
theorem tvDist_toMeasure_matrixCokerClass_le {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ) (u : ℤ)
    {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ n : ℕ,
      MeasureTheory.tvDist
        ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass).toMeasure
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixCokerClass).toMeasure ≤
        C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_matrixCokerClass_le hI hB u hθ
  exact ⟨C, hC_pos, fun n ↦ by rw [← pmfTvDist_eq_tvDist_toMeasure]; exact hC n⟩

/-- `MeasureTheory.tvDist` bridge for asymptotic cokernel universality. -/
theorem tendsto_tvDist_toMeasure_matrixCokerClass_zero {μ : PMF R}
    (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ) (u : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦
      MeasureTheory.tvDist
        ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass).toMeasure
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixCokerClass).toMeasure)
      Filter.atTop (nhds 0) := by
  simpa only [← pmfTvDist_eq_tvDist_toMeasure] using
    tendsto_pmfTvDist_matrixCokerClass_zero hI hB u

/-- **Main Universality Theorem, Part (B), quantitative form (`thm:firsttheorem:estimate`)**:
joint $(\mathrm{coker}, \det)$ total-variation distance for square matrices decays as
$O(\theta^n)$ for any $\theta > \mathrm{maxL2LinfBound}(R, \mu)$. -/
theorem pmfTvDist_matrixCokerClass_det_le {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n n μ).map fun M ↦ (matrixCokerClass M, M.det))
        ((haarMatrixPMF R n n).map fun M ↦ (matrixCokerClass M, M.det)) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_slInvariant_le.{u, u} hI hB 0 hθ
  exact ⟨C, hC_pos, fun n ↦
    hC n n (add_zero _).symm (fun M ↦ (matrixCokerClass M, M.det)) fun A s ↦ by
      simp [matrixCokerClass_mul_sl]⟩

/-- **Main Universality Theorem, Part (B), asymptotic form (`thm:firsttheorem:estimate`)**:
the total-variation distance between $(\mathrm{coker}(\mathcal{M}_{n,n}), \det(\mathcal{M}_{n,n}))$
and $(\mathrm{coker}(\mathcal{U}_{n,n}), \det(\mathcal{U}_{n,n}))$ tends to $0$. -/
theorem tendsto_pmfTvDist_matrixCokerClass_det_zero {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) :
    Filter.Tendsto (fun n : ℕ ↦
      pmfTvDist ((iidMatrixPMF n n μ).map fun M ↦ (matrixCokerClass M, M.det))
        ((haarMatrixPMF R n n).map fun M ↦ (matrixCokerClass M, M.det)))
      Filter.atTop (nhds 0) :=
  tendsto_zero_of_exp_bound_all_gt hI (fun _ ↦ pmfTvDist_nonneg _ _) fun _ hθ ↦
    pmfTvDist_matrixCokerClass_det_le hI hB hθ

/-- `MeasureTheory.tvDist` bridge for asymptotic joint $(\mathrm{coker}, \det)$ universality. -/
theorem tendsto_tvDist_toMeasure_matrixCokerClass_det_zero
    [MeasurableSpace R] [MeasurableSingletonClass R]
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ) :
    Filter.Tendsto (fun n : ℕ ↦
      MeasureTheory.tvDist
        ((iidMatrixPMF n n μ).map fun M ↦ (matrixCokerClass M, M.det)).toMeasure
        ((haarMatrixPMF R n n).map fun M ↦ (matrixCokerClass M, M.det)).toMeasure)
      Filter.atTop (nhds 0) := by
  simpa only [← pmfTvDist_eq_tvDist_toMeasure] using
    tendsto_pmfTvDist_matrixCokerClass_det_zero hI hB

/-- **Main Universality Theorem, Part (C), column-span quantitative form
(`thm:firsttheorem:estimate`, `Main_File.tex` lines 217–219, 670–678)**:
the total-variation distance between `matrixColSpan` of $\mathcal{M}_{n,n+u}$ and
$\mathcal{U}_{n,n+u}$ decays as $O(\theta^n)$ for any $\theta > \mathrm{maxL2LinfBound}(R, \mu)$. -/
theorem pmfTvDist_matrixColSpan_le {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixColSpan)
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixColSpan) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_slInvariant_toNat_le.{u, u} hI hB u hθ
  exact ⟨C, hC_pos, fun n ↦ hC n matrixColSpan fun A s ↦ matrixColSpan_mul_sl A s⟩

/-- **Main Universality Theorem, Part (C), column-span asymptotic form**:
the total-variation distance between column spans of $\mathcal{M}_{n,n+u}$ and
$\mathcal{U}_{n,n+u}$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_pmfTvDist_matrixColSpan_zero {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (u : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixColSpan)
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixColSpan))
      Filter.atTop (nhds 0) :=
  tendsto_pmfTvDist_slInvariant_zero hI hB u (fun _ ↦ matrixColSpan)
    fun _ A s ↦ matrixColSpan_mul_sl A s

/-- **Main Universality Theorem, Part (C), joint $(\mathrm{span}, \det)$ quantitative form
(`thm:firsttheorem:estimate`, `Main_File.tex` lines 217–219, 679–688)**:
for square $n \times n$ matrices, the total-variation distance between
$(\mathrm{span}(\mathcal{M}_{n,n}), \det(\mathcal{M}_{n,n}))$ and
$(\mathrm{span}(\mathcal{U}_{n,n}), \det(\mathcal{U}_{n,n}))$ decays as $O(\theta^n)$. -/
theorem pmfTvDist_matrixColSpan_det_le {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n n μ).map fun M ↦ (matrixColSpan M, M.det))
        ((haarMatrixPMF R n n).map fun M ↦ (matrixColSpan M, M.det)) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_slInvariant_le.{u, u} hI hB 0 hθ
  exact ⟨C, hC_pos, fun n ↦
    hC n n (add_zero _).symm (fun M ↦ (matrixColSpan M, M.det)) fun A s ↦ by
      simp [matrixColSpan_mul_sl]⟩

/-- **Main Universality Theorem, Part (C), joint $(\mathrm{span}, \det)$ asymptotic form**:
the total-variation distance between $(\mathrm{span}(\mathcal{M}_{n,n}), \det(\mathcal{M}_{n,n}))$
and $(\mathrm{span}(\mathcal{U}_{n,n}), \det(\mathcal{U}_{n,n}))$ tends to $0$. -/
theorem tendsto_pmfTvDist_matrixColSpan_det_zero {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) :
    Filter.Tendsto (fun n : ℕ ↦
      pmfTvDist ((iidMatrixPMF n n μ).map fun M ↦ (matrixColSpan M, M.det))
        ((haarMatrixPMF R n n).map fun M ↦ (matrixColSpan M, M.det)))
      Filter.atTop (nhds 0) :=
  tendsto_zero_of_exp_bound_all_gt hI (fun _ ↦ pmfTvDist_nonneg _ _) fun _ hθ ↦
    pmfTvDist_matrixColSpan_det_le hI hB hθ

/-- **First Corollary of the Main Universality Theorem (`Main_File.tex`, lines 228–231)**:
for any finite $R$-module `A` and any integer offset $u \in \mathbb{Z}$ (in particular $u \ge 0$),
the probability that $\mathrm{coker}(\mathcal{M}_{n, n+u}) \cong A$ converges as $n \to \infty$
to the Sawin--Wood limiting weight `sawinWoodWeight R A u`. -/
theorem tendsto_iidMatrix_coker_prob (A : Type v) [AddCommGroup A] [Module R A] [Finite A]
    {μ : PMF R} (hI : NotIdealCosetSupported R μ) (hB : NotAffineSubringSupported R μ) (u : ℤ) :
    let _ : Module.Finite R A := .of_finite
    Filter.Tendsto (fun n : ℕ ↦
        ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass).toProbDist
          (FinModIsoClass.of R A))
      Filter.atTop (nhds (sawinWoodWeight R A u)) := by
  let _ : Module.Finite R A := .of_finite
  have hhaar := tendsto_haarMatrix_coker_prob R A u
  have htv := tendsto_pmfTvDist_matrixCokerClass_zero hI hB u
  have hdiff : Filter.Tendsto (fun n : ℕ ↦
      ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass).toProbDist
          (FinModIsoClass.of R A) -
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixCokerClass).toProbDist
          (FinModIsoClass.of R A))
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htv
    rw [Real.norm_eq_abs]
    exact abs_toProbDist_sub_le_pmfTvDist _ _ (FinModIsoClass.of R A)
  have hadd := hdiff.add hhaar
  simpa only [sub_add_cancel, zero_add] using hadd

/-- **Second Corollary of the Main Universality Theorem, quantitative form
(`Main_File.tex`, lines 234–236)**:
the total-variation distance between $\det(\mathcal{M}_{n,n})$ and $\det(\mathcal{U}_{n,n})$
decays as $O(\theta^n)$ for any $\theta > \mathrm{maxL2LinfBound}(R, \mu)$. -/
theorem pmfTvDist_det_le {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) {θ : ℝ} (hθ : maxL2LinfBound R μ < θ) :
    ∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n n μ).map Matrix.det)
        ((haarMatrixPMF R n n).map Matrix.det) ≤ C * θ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := pmfTvDist_slInvariant_le.{u, u} hI hB 0 hθ
  exact ⟨C, hC_pos, fun n ↦ hC n n (add_zero _).symm Matrix.det fun A s ↦ det_mul_sl A s⟩

/-- **Second Corollary of the Main Universality Theorem, asymptotic TV form
(`Main_File.tex`, lines 234–236)**:
the total-variation distance between $\det(\mathcal{M}_{n,n})$ and $\det(\mathcal{U}_{n,n})$
tends to $0$ as $n \to \infty$. -/
theorem tendsto_pmfTvDist_det_zero {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) :
    Filter.Tendsto (fun n : ℕ ↦
      pmfTvDist ((iidMatrixPMF n n μ).map Matrix.det)
        ((haarMatrixPMF R n n).map Matrix.det))
      Filter.atTop (nhds 0) :=
  tendsto_zero_of_exp_bound_all_gt hI (fun _ ↦ pmfTvDist_nonneg _ _) fun _ hθ ↦
    pmfTvDist_det_le hI hB hθ

/-- **Second Corollary of the Main Universality Theorem, pointwise asymptotic equivalence
(`Main_File.tex`, lines 234–236)**:
for every $r \in R$, $\mathbb{P}(\det(\mathcal{M}_{n,n}) = r) -
\mathbb{P}(\det(\mathcal{U}_{n,n}) = r) \to 0$ as $n \to \infty$. -/
theorem tendsto_iidMatrix_det_prob_sub_haar {μ : PMF R} (hI : NotIdealCosetSupported R μ)
    (hB : NotAffineSubringSupported R μ) (r : R) :
    Filter.Tendsto (fun n : ℕ ↦
      ((iidMatrixPMF n n μ).map Matrix.det).toProbDist r -
        ((haarMatrixPMF R n n).map Matrix.det).toProbDist r)
      Filter.atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (tendsto_pmfTvDist_det_zero hI hB)
  rw [Real.norm_eq_abs]
  exact abs_toProbDist_sub_le_pmfTvDist _ _ r

end MainUniversality

end Papers.arxiv_2601_10821
