module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "A certified lower
   bound on the quantum-capacity threshold of the depolarizing channel", arXiv:2608.15870,
   https://arxiv.org/abs/2608.15870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.GershgorinComponent
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Appendix A: Spectral, Polar-Factor, and Entropy Soundness Lemmas

This module formalizes Appendix A of arXiv:2608.15870 ("A certified lower bound on the
quantum-capacity threshold of the depolarizing channel"):

- **Lemma A1 (`lem:gershgorin`)**: Inflated Gershgorin intervals with exact eigenvalue component
  counting under Hermitian perturbations bounded in `ℓ²` operator norm.
- **Lemma A2 (`lem:polar`)**: Polar-factor invertibility and `ℓ²` perturbation bound
  `‖V - U‖₂ ≤ max(1 - √(1 - δ), √(1 + δ) - 1)` when `‖Vᴴ V - I‖_F ≤ δ < 1`.
- **Corollary (the transform bound)**: `‖Uᴴ C U - Vᴴ B V‖₂ ≤ M + ρ ‖B‖_F (1 + ‖V‖₂)` and
  eigenvalue enclosure for exact Hermitian blocks `C`.
- **Lemma A3 (`lem:entropy`)**: Von Neumann entropy enclosure from clipped spectral components,
  the rational bracket `367879 / 10^6 < 1 / e < 367880 / 10^6`, and the directed rational
  `atanh` logarithm series tail bound used by the exact-arithmetic verifier.
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### Explicit `ℓ²` operator norm and Frobenius norm accessors -/

open scoped Matrix.Norms.L2Operator in
/-- The `ℓ²` operator norm `‖A‖₂` of a complex matrix, from `Matrix.Norms.L2Operator`. -/
noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  ‖A‖

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm `‖A‖_F = (∑_{i,j} |A_{ij}|²)^{1/2}`, from `Matrix.Norms.Frobenius`. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ‖A‖

/-- Nonnegativity of the `ℓ²` operator norm. -/
lemma l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_nonneg A

/-- Nonnegativity of the Frobenius norm. -/
lemma frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg A

/-- Squared Frobenius norm as the sum of squared entry moduli. -/
lemma frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]

/-- The Frobenius norm of the zero matrix is `0`. -/
lemma frobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℂ) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [frobeniusNorm]

/-- For every complex matrix `A`, `‖A‖₂ ≤ ‖A‖_F`. -/
theorem l2OpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    l2OpNorm A ≤ frobeniusNorm A := by
  by_cases hn : Nonempty n
  · have hsq : l2OpNorm A ^ 2 ≤ frobeniusNorm A ^ 2 := by
      open scoped Matrix.Norms.L2Operator in
      have hG := Matrix.posSemidef_conjTranspose_mul_self A
      have h1 : l2OpNorm A ^ 2 = hG.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
        Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      have he (k : Fin (Fintype.card n)) :
          hG.isHermitian.eigenvalues (e k) = hG.isHermitian.eigenvalues₀ k := by
        simp [IsHermitian.eigenvalues, e]
      have h2 : hG.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
          ∑ i : n, hG.isHermitian.eigenvalues i := by
        rw [← he ⟨0, Fintype.card_pos⟩]
        exact Finset.single_le_sum (fun i _ ↦ hG.eigenvalues_nonneg i) (Finset.mem_univ _)
      have h3 : ∑ i : n, hG.isHermitian.eigenvalues i = (Aᴴ * A).trace.re := by
        have ht := hG.isHermitian.trace_eq_sum_eigenvalues
        have hre := congrArg Complex.re ht
        simpa [Complex.re_sum] using hre.symm
      have h4 : (Aᴴ * A).trace.re = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
        rw [trace_mul_comm]
        exact Matrix.re_trace_mul_conjTranspose_self A
      rw [h1, frobeniusNorm_sq]
      linarith
    exact (sq_le_sq₀ (l2OpNorm_nonneg A) (frobeniusNorm_nonneg A)).mp hsq
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hz : l2OpNorm A = 0 := by
      open scoped Matrix.Norms.L2Operator in
      have hA : A = 0 := Subsingleton.elim A 0
      simp [l2OpNorm, hA]
    rw [hz]
    exact frobeniusNorm_nonneg A

/-! ### Lemma A1: Inflated Gershgorin with component counting -/

/-- The `i`-th inflated Gershgorin interval `[T_{ii} - s_i - D ε, T_{ii} + s_i + D ε]` of a
Hermitian matrix `T` with off-diagonal row-sum upper bounds `s` and perturbation radius `ε`. -/
def inflatedGershgorinInterval {ι : Type*} [Fintype ι] (T : Matrix ι ι ℂ) (s : ι → ℝ)
    (ε : ℝ) (i : ι) : Set ℝ :=
  Set.Icc ((T i i).re - s i - (Fintype.card ι : ℝ) * ε)
    ((T i i).re + s i + (Fintype.card ι : ℝ) * ε)

/-- With zero off-diagonal radius and zero perturbation inflation, `inflatedGershgorinInterval`
collapses to the singleton interval `[Re(T_{ii}), Re(T_{ii})]`. -/
lemma inflatedGershgorinInterval_zero_radius {ι : Type*} [Fintype ι] (T : Matrix ι ι ℂ) (i : ι) :
    inflatedGershgorinInterval T (fun _ ↦ 0) 0 i = Set.Icc (T i i).re (T i i).re := by
  simp [inflatedGershgorinInterval]

private lemma charpoly_roots_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H.charpoly.roots = Multiset.map (fun k : ι ↦ (hH.eigenvalues k : ℂ)) Finset.univ.val := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hcp : H.charpoly = (diagonal (fun k ↦ (hH.eigenvalues k : ℂ))).charpoly := by
    calc
      H.charpoly = (U * diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * Uᴴ).charpoly :=
        congrArg Matrix.charpoly hH.spectral_theorem
      _ = (Uᴴ * (U * diagonal (fun k ↦ (hH.eigenvalues k : ℂ)))).charpoly :=
        Matrix.charpoly_mul_comm _ _
      _ = (diagonal (fun k ↦ (hH.eigenvalues k : ℂ))).charpoly := by
        rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  rw [hcp, Matrix.charpoly_diagonal]
  have hroots :
      (∏ k : ι, (Polynomial.X - Polynomial.C (hH.eigenvalues k : ℂ))).roots =
        ∑ k : ι, (Polynomial.X - Polynomial.C (hH.eigenvalues k : ℂ)).roots :=
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _)
  rw [hroots, Finset.sum_eq_multiset_sum]
  simp only [Polynomial.roots_X_sub_C]
  have hmap :
      Multiset.map (fun x : ι ↦ ({(hH.eigenvalues x : ℂ)} : Multiset ℂ)) Finset.univ.val =
        Multiset.map (fun z : ℂ ↦ ({z} : Multiset ℂ))
          (Multiset.map (fun k : ι ↦ (hH.eigenvalues k : ℂ)) Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Multiset.sum_map_singleton]

private lemma gershgorinDisc_re_subset_inflated {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T E : Matrix ι ι ℂ} {s : ι → ℝ} {ε : ℝ}
    (hE : l2OpNorm E ≤ ε) (hs : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖T i j‖ ≤ s i)
    (i : ι) {z : ℂ} (hz : z ∈ (T + E).gershgorinDisc i) :
    z.re ∈ inflatedGershgorinInterval T s ε i := by
  have hε : 0 ≤ ε := (l2OpNorm_nonneg E).trans hE
  have hentry (a b : ι) : ‖E a b‖ ≤ ε := by
    open scoped Matrix.Norms.L2Operator in
    exact (Matrix.norm_apply_le_l2_opNorm E a b).trans hE
  have hrow : (T + E).offDiagRowSum i ≤ s i + ((Fintype.card ι : ℝ) - 1) * ε := by
    have hcard : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Nat.cast_sub hpos, Nat.cast_one]
    calc
      (T + E).offDiagRowSum i
          = ∑ j ∈ Finset.univ.erase i, ‖T i j + E i j‖ := rfl
      _ ≤ ∑ j ∈ Finset.univ.erase i, (‖T i j‖ + ‖E i j‖) :=
            Finset.sum_le_sum fun j _ ↦ norm_add_le _ _
      _ = (∑ j ∈ Finset.univ.erase i, ‖T i j‖) + ∑ j ∈ Finset.univ.erase i, ‖E i j‖ :=
            Finset.sum_add_distrib
      _ ≤ s i + ∑ _j ∈ Finset.univ.erase i, ε :=
            add_le_add (hs i) (Finset.sum_le_sum fun j _ ↦ hentry i j)
      _ = s i + ((Fintype.card ι : ℝ) - 1) * ε := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hdist : ‖z - T i i‖ ≤ s i + (Fintype.card ι : ℝ) * ε := by
    rw [Matrix.mem_gershgorinDisc_iff] at hz
    have hsub : z - T i i = (z - (T + E) i i) + E i i := by
      rw [Matrix.add_apply]; ring
    calc
      ‖z - T i i‖ = ‖(z - (T + E) i i) + E i i‖ := congrArg norm hsub
      _ ≤ ‖z - (T + E) i i‖ + ‖E i i‖ := norm_add_le _ _
      _ ≤ (T + E).offDiagRowSum i + ε := add_le_add hz (hentry i i)
      _ ≤ s i + ((Fintype.card ι : ℝ) - 1) * ε + ε := by linarith
      _ = s i + (Fintype.card ι : ℝ) * ε := by ring
  have hre : |z.re - (T i i).re| ≤ s i + (Fintype.card ι : ℝ) * ε := by
    calc
      |z.re - (T i i).re| = |(z - T i i).re| := by simp
      _ ≤ ‖z - T i i‖ := Complex.abs_re_le_norm _
      _ ≤ s i + (Fintype.card ι : ℝ) * ε := hdist
  rw [abs_le] at hre
  exact ⟨by linarith, by linarith⟩

/-- **Lemma A1, part 1 (`lem:gershgorin`)**: Every eigenvalue of the perturbed Hermitian matrix
`H = T + E` lies in the union of the inflated Gershgorin intervals `⋃ i, Ĝ_i`. -/
theorem eigenvalue_mem_iUnion_inflatedGershgorin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T E : Matrix ι ι ℂ} (hH : (T + E).IsHermitian) {s : ι → ℝ} {ε : ℝ}
    (hE : l2OpNorm E ≤ ε) (hs : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖T i j‖ ≤ s i) (k : ι) :
    hH.eigenvalues k ∈ ⋃ i : ι, inflatedGershgorinInterval T s ε i := by
  have hroot : (T + E).charpoly.IsRoot (hH.eigenvalues k : ℂ) := by
    have hmem : (hH.eigenvalues k : ℂ) ∈ (T + E).charpoly.roots := by
      rw [charpoly_roots_hermitian hH]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    exact Polynomial.isRoot_of_mem_roots hmem
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_isRoot_charpoly hroot
  have hre := gershgorinDisc_re_subset_inflated hE hs i hi
  rw [Complex.ofReal_re] at hre
  exact Set.mem_iUnion.mpr ⟨i, hre⟩

/-- **Lemma A1, part 2 (`lem:gershgorin`)**: If the union of inflated Gershgorin intervals splits
into a closed component `U = ⋃ i ∈ S, Ĝ_i` disjoint from `V = ⋃ i ∉ S, Ĝ_i`, then `H = T + E`
has exactly `S.card` eigenvalues (with multiplicity) in `U`. -/
theorem card_eigenvalues_mem_inflatedGershgorin_component {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T E : Matrix ι ι ℂ} (hH : (T + E).IsHermitian) {s : ι → ℝ} {ε : ℝ}
    (hE : l2OpNorm E ≤ ε) (hs : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖T i j‖ ≤ s i)
    (S : Finset ι)
    (hdisj : Disjoint (⋃ i ∈ S, inflatedGershgorinInterval T s ε i)
      (⋃ i ∈ Sᶜ, inflatedGershgorinInterval T s ε i))
    [DecidablePred (· ∈ ⋃ i ∈ S, inflatedGershgorinInterval T s ε i)] :
    (Finset.univ.filter fun k : ι ↦
        hH.eigenvalues k ∈ ⋃ i ∈ S, inflatedGershgorinInterval T s ε i).card = S.card := by
  classical
  let U : Set ℝ := ⋃ i ∈ S, inflatedGershgorinInterval T s ε i
  let V : Set ℝ := ⋃ i ∈ Sᶜ, inflatedGershgorinInterval T s ε i
  let Uc : Set ℂ := {z : ℂ | z.re ∈ U}
  let Vc : Set ℂ := {z : ℂ | z.re ∈ V}
  have hU_closed : IsClosed U :=
    S.finite_toSet.isClosed_biUnion fun i _ ↦ isClosed_Icc
  have hV_closed : IsClosed V :=
    Sᶜ.finite_toSet.isClosed_biUnion fun i _ ↦ isClosed_Icc
  have hUc_closed : IsClosed Uc := hU_closed.preimage Complex.continuous_re
  have hVc_closed : IsClosed Vc := hV_closed.preimage Complex.continuous_re
  have hdisj_c : Disjoint Uc Vc := by
    rw [Set.disjoint_left]
    intro z hzU hzV
    exact Set.disjoint_left.mp hdisj hzU hzV
  have hcov : (T + E).gershgorinRegion ⊆ Uc ∪ Vc := by
    intro z hz
    rw [Matrix.mem_gershgorinRegion_iff] at hz
    obtain ⟨i, hi⟩ := hz
    have hre := gershgorinDisc_re_subset_inflated hE hs i hi
    by_cases hiS : i ∈ S
    · exact Or.inl (Set.mem_biUnion hiS hre)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_compl.mpr hiS) hre)
  have hcard := Matrix.card_roots_charpoly_filter_eq_of_isClosed_disjoint_cover
    (A := T + E) hUc_closed hVc_closed hdisj_c hcov
  have hlhs :
      ((T + E).charpoly.roots.filter (· ∈ Uc)).card =
        (Finset.univ.filter fun k : ι ↦ hH.eigenvalues k ∈ U).card := by
    rw [charpoly_roots_hermitian hH, Multiset.filter_map, Multiset.card_map]
    simp only [Uc, Function.comp_def, Set.mem_ofPred_eq, Complex.ofReal_re]
    rfl
  have hrhs :
      (Finset.univ.filter fun i : ι ↦ (T + E) i i ∈ Uc).card = S.card := by
    have hfilt : (Finset.univ.filter fun i : ι ↦ (T + E) i i ∈ Uc) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Uc, Set.mem_ofPred_eq]
      have hself : ((T + E) i i).re ∈ inflatedGershgorinInterval T s ε i :=
        gershgorinDisc_re_subset_inflated hE hs i (Matrix.self_mem_gershgorinDisc (T + E) i)
      constructor
      · intro hmem
        by_contra hiS
        exact Set.disjoint_left.mp hdisj hmem (Set.mem_biUnion (Finset.mem_compl.mpr hiS) hself)
      · intro hiS
        exact Set.mem_biUnion hiS hself
    rw [hfilt]
  rw [← hlhs, hcard, hrhs]

/-- Interval-component version of Lemma A1: if `[a, b]` contains all inflated Gershgorin intervals
for `i ∈ S` and is disjoint from all inflated Gershgorin intervals for `i ∉ S`, then `[a, b]`
contains exactly `S.card` eigenvalues of `H = T + E` (with multiplicity). -/
theorem card_eigenvalues_mem_Icc_of_inflatedGershgorin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T E : Matrix ι ι ℂ} (hH : (T + E).IsHermitian) {s : ι → ℝ} {ε a b : ℝ}
    (hE : l2OpNorm E ≤ ε) (hs : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖T i j‖ ≤ s i)
    (S : Finset ι)
    (hsub : ∀ i ∈ S, inflatedGershgorinInterval T s ε i ⊆ Set.Icc a b)
    (hsep : ∀ i ∉ S, Disjoint (Set.Icc a b) (inflatedGershgorinInterval T s ε i)) :
    (Finset.univ.filter fun k : ι ↦ hH.eigenvalues k ∈ Set.Icc a b).card = S.card := by
  classical
  let U : Set ℝ := ⋃ i ∈ S, inflatedGershgorinInterval T s ε i
  have hdisj : Disjoint U (⋃ i ∈ Sᶜ, inflatedGershgorinInterval T s ε i) := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    rcases Set.mem_iUnion₂.mp hxU with ⟨i, hiS, hxi⟩
    rcases Set.mem_iUnion₂.mp hxV with ⟨j, hjS, hxj⟩
    exact Set.disjoint_left.mp (hsep j (Finset.mem_compl.mp hjS)) (hsub i hiS hxi) hxj
  have hU_card := card_eigenvalues_mem_inflatedGershgorin_component hH hE hs S hdisj
  have hfilt :
      (Finset.univ.filter fun k : ι ↦ hH.eigenvalues k ∈ Set.Icc a b) =
        (Finset.univ.filter fun k : ι ↦ hH.eigenvalues k ∈ U) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hkab
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (eigenvalue_mem_iUnion_inflatedGershgorin hH hE hs k)
      by_cases hiS : i ∈ S
      · exact Set.mem_biUnion hiS hi
      · exact absurd hi (Set.disjoint_left.mp (hsep i hiS) hkab)
    · intro hkU
      rcases Set.mem_iUnion₂.mp hkU with ⟨i, hiS, hki⟩
      exact hsub i hiS hki
  rw [hfilt]
  exact hU_card

/-! ### Lemma A2: Polar-factor perturbation and Corollary (transform bound) -/

/-- The polar-factor `ℓ²` distance bound `max(1 - √(1 - δ), √(1 + δ) - 1)` of Lemma A2. -/
noncomputable def polarRadiusBound (δ : ℝ) : ℝ :=
  max (1 - Real.sqrt (1 - δ)) (Real.sqrt (1 + δ) - 1)

/-- Nonnegativity of `polarRadiusBound δ` for `δ ≥ 0`. -/
lemma polarRadiusBound_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ polarRadiusBound δ := by
  unfold polarRadiusBound
  refine le_max_of_le_right ?_
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + δ) := by
    have hle : (1 : ℝ) ≤ 1 + δ := by linarith
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + δ) := Real.sqrt_le_sqrt hle
  linarith

/-- At zero Gram defect, `polarRadiusBound 0 = 0`. -/
lemma polarRadiusBound_zero : polarRadiusBound 0 = 0 := by
  simp [polarRadiusBound]

/-- **Lemma A2 (`lem:polar`)**: If a square complex matrix `V` satisfies `‖Vᴴ V - I‖_F ≤ δ < 1`,
then `V` is invertible, its unitary polar factor `U` in `V = U (Vᴴ V)^{1/2}` exists (and is
unique), and `‖V - U‖₂ ≤ max(1 - √(1 - δ), √(1 + δ) - 1)`. -/
theorem polar_factor_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) {δ : ℝ} (hV : frobeniusNorm (Vᴴ * V - 1) ≤ δ) (hδ : δ < 1) :
    IsUnit V.det ∧
      ∃! U : Matrix ι ι ℂ,
        U ∈ unitaryGroup ι ℂ ∧ V = U * CFC.sqrt (Vᴴ * V) ∧
          l2OpNorm (V - U) ≤ polarRadiusBound δ := by
  have hG : (Vᴴ * V).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have hG_herm : (Vᴴ * V).IsHermitian := hG.isHermitian
  have hdiff_norm : l2OpNorm (Vᴴ * V - 1) ≤ δ :=
    (l2OpNorm_le_frobeniusNorm (Vᴴ * V - 1)).trans hV
  -- Every eigenvalue `λ_i` of `Vᴴ V` satisfies `|λ_i - 1| ≤ δ`, hence `1 - δ ≤ λ_i ≤ 1 + δ`.
  have heig_bound (i : ι) : |hG_herm.eigenvalues i - 1| ≤ δ := by
    open scoped Matrix.Norms.L2Operator in
    let v : EuclideanSpace ℂ ι := hG_herm.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hG_herm.eigenvectorBasis.norm_eq_one i
    have hmul : (EuclideanSpace.equiv ι ℂ).symm ((Vᴴ * V - 1) *ᵥ v.ofLp) =
        ((hG_herm.eigenvalues i - 1 : ℝ) : ℂ) • v := by
      apply WithLp.ofLp_injective 2
      have hvec : (Vᴴ * V) *ᵥ v.ofLp = ((hG_herm.eigenvalues i : ℝ) : ℂ) • v.ofLp := by
        ext j
        have hj := congr_fun (hG_herm.mulVec_eigenvectorBasis i) j
        simpa only [v, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using hj
      change ((Vᴴ * V - 1) *ᵥ v.ofLp) = ((hG_herm.eigenvalues i - 1 : ℝ) : ℂ) • v.ofLp
      rw [sub_mulVec, one_mulVec, hvec]
      ext j
      simp [sub_mul]
    have hnorm : ‖(EuclideanSpace.equiv ι ℂ).symm ((Vᴴ * V - 1) *ᵥ v.ofLp)‖ =
        |hG_herm.eigenvalues i - 1| := by
      rw [hmul, norm_smul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hle : ‖(EuclideanSpace.equiv ι ℂ).symm ((Vᴴ * V - 1) *ᵥ v.ofLp)‖ ≤
        l2OpNorm (Vᴴ * V - 1) * ‖v‖ := by
      simpa only [l2OpNorm] using (Vᴴ * V - 1).l2_opNorm_mulVec v
    rw [hnorm, hv, mul_one] at hle
    exact hle.trans hdiff_norm
  have heig_pos (i : ι) : 0 < hG_herm.eigenvalues i := by
    have hb := (abs_le.mp (heig_bound i)).1
    linarith
  have hG_posDef : (Vᴴ * V).PosDef :=
    hG_herm.posDef_iff_eigenvalues_pos.mpr heig_pos
  have hdet_unit : IsUnit V.det := by
    have hdet_ne : (Vᴴ * V).det ≠ 0 := by
      have hpos : 0 < (Vᴴ * V).det.re := by
        have hp := hG_posDef.det_pos
        exact (RCLike.pos_iff.mp hp).1
      intro hz
      rw [hz, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    rw [Matrix.det_mul] at hdet_ne
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_ne)
  -- `CFC.sqrt (Vᴴ V)` is Hermitian and invertible with eigenvalues `√(λ_i)`.
  have hsqrt_eq :
      CFC.sqrt (Vᴴ * V) =
        (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
          diagonal (fun i ↦ (Real.sqrt (hG_herm.eigenvalues i) : ℂ)) *
          (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    have hspec : Vᴴ * V =
        (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
          diagonal (fun i ↦ (hG_herm.eigenvalues i : ℂ)) *
          (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := hG_herm.spectral_theorem
    let D : Matrix ι ι ℂ := diagonal (fun i ↦ (Real.sqrt (hG_herm.eigenvalues i) : ℂ))
    let S : Matrix ι ι ℂ :=
      (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) * D *
        (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
    have hD_psd : D.PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ by
        exact_mod_cast Real.sqrt_nonneg (hG_herm.eigenvalues i)
    have hS_psd : S.PosSemidef :=
      hD_psd.mul_mul_conjTranspose_same (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)
    have hS_sq : S * S = Vᴴ * V := by
      have hU_mul : (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
        Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary
      have hD_sq : D * D = diagonal (fun i ↦ (hG_herm.eigenvalues i : ℂ)) := by
        rw [diagonal_mul_diagonal]
        congr 1; funext i
        exact_mod_cast Real.mul_self_sqrt (heig_pos i).le
      calc
        S * S = (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) * D *
            ((hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
              (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)) * D *
            (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
              simp only [S, Matrix.mul_assoc]
        _ = (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) * (D * D) *
            (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
              rw [hU_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = Vᴴ * V := by rw [hD_sq, ← hspec]
    have hsqrt_S : CFC.sqrt (S * S) = S := CFC.sqrt_mul_self S hS_psd.nonneg
    rw [hS_sq] at hsqrt_S
    exact hsqrt_S
  have hsqrt_unit : IsUnit (CFC.sqrt (Vᴴ * V)).det := by
    have hsq : (CFC.sqrt (Vᴴ * V)).det * (CFC.sqrt (Vᴴ * V)).det = (Vᴴ * V).det := by
      rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self _ hG.nonneg]
    have hG_unit : IsUnit (Vᴴ * V).det := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose]
      exact (isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hdet_unit))).mul
        hdet_unit
    rw [← hsq] at hG_unit
    exact isUnit_of_mul_isUnit_left hG_unit
  obtain ⟨U, hU_mem, hU_eq⟩ := Matrix.exists_unitary_polar V
  have hV_sub_U : l2OpNorm (V - U) ≤ polarRadiusBound δ := by
    open scoped Matrix.Norms.L2Operator in
    have hfactor : V - U = U * (CFC.sqrt (Vᴴ * V) - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hU_eq]
    have hU_norm : l2OpNorm (V - U) = l2OpNorm (CFC.sqrt (Vᴴ * V) - 1) := by
      rw [l2OpNorm, l2OpNorm, hfactor]
      let u : unitary (Matrix ι ι ℂ) := ⟨U, hU_mem⟩
      exact CStarRing.norm_coe_unitary_mul u (CFC.sqrt (Vᴴ * V) - 1)
    rw [hU_norm]
    have hsub_eq :
        CFC.sqrt (Vᴴ * V) - 1 =
          (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
            diagonal (fun i ↦ ((Real.sqrt (hG_herm.eigenvalues i) - 1 : ℝ) : ℂ)) *
            (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
      have hU_mul : (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
          (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
        Unitary.coe_mul_star_self hG_herm.eigenvectorUnitary
      rw [hsqrt_eq]
      calc
        (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
            diagonal (fun i ↦ (Real.sqrt (hG_herm.eigenvalues i) : ℂ)) *
            (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ - 1
            = (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
                diagonal (fun i ↦ (Real.sqrt (hG_herm.eigenvalues i) : ℂ)) *
                (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ -
              (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) * (1 : Matrix ι ι ℂ) *
                (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
                  rw [Matrix.mul_one, hU_mul]
        _ = (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
              (diagonal (fun i ↦ (Real.sqrt (hG_herm.eigenvalues i) : ℂ)) - 1) *
              (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
                rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by
              congr 2
              ext i j
              by_cases hij : i = j <;> simp [hij]
    let uG : unitary (Matrix ι ι ℂ) := hG_herm.eigenvectorUnitary
    let uGs : unitary (Matrix ι ι ℂ) := star uG
    rw [l2OpNorm, hsub_eq,
      show (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = (uGs : Matrix ι ι ℂ) from rfl,
      show (hG_herm.eigenvectorUnitary : Matrix ι ι ℂ) = (uG : Matrix ι ι ℂ) from rfl,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    have hδ_nn : 0 ≤ δ := (l2OpNorm_nonneg _).trans hdiff_norm
    refine (pi_norm_le_iff_of_nonneg (polarRadiusBound_nonneg hδ_nn)).2 fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hb := abs_le.mp (heig_bound i)
    have hlo : Real.sqrt (1 - δ) ≤ Real.sqrt (hG_herm.eigenvalues i) :=
      Real.sqrt_le_sqrt (by linarith)
    have hhi : Real.sqrt (hG_herm.eigenvalues i) ≤ Real.sqrt (1 + δ) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : 1 - Real.sqrt (1 - δ) ≤ polarRadiusBound δ := le_max_left _ _
      linarith
    · have : Real.sqrt (1 + δ) - 1 ≤ polarRadiusBound δ := le_max_right _ _
      linarith
  refine ⟨hdet_unit, U, ⟨hU_mem, hU_eq.symm, hV_sub_U⟩, ?_⟩
  rintro U' ⟨_, hU'_eq, _⟩
  have heq : U' * CFC.sqrt (Vᴴ * V) = U * CFC.sqrt (Vᴴ * V) := hU'_eq.symm.trans hU_eq.symm
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mpr hsqrt_unit
  exact hunit.mul_right_cancel heq

/-- The assembled transform error `M + ρ ‖B‖_F (1 + ‖V‖₂)` from the Appendix A Corollary. -/
noncomputable def transformErrorBound (M δ normB_F normV_2 : ℝ) : ℝ :=
  M + polarRadiusBound δ * normB_F * (1 + normV_2)

/-- At zero center error and zero Gram defect, `transformErrorBound` vanishes. -/
lemma transformErrorBound_zero (normB_F normV_2 : ℝ) :
    transformErrorBound 0 0 normB_F normV_2 = 0 := by
  simp [transformErrorBound, polarRadiusBound_zero]

/-- **Appendix A Corollary (the transform bound)**: If `C` and `B` are Hermitian with
`‖C - B‖_F ≤ M`, `V` has Gram defect `‖Vᴴ V - I‖_F ≤ δ < 1`, and `U` is its unitary polar factor
(`V = U (Vᴴ V)^{1/2}`), then `Uᴴ C U` has the same characteristic polynomial as `C` and
`‖Uᴴ C U - Vᴴ B V‖₂ ≤ M + ρ ‖B‖_F (1 + ‖V‖₂)`. -/
theorem transform_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C B V U : Matrix ι ι ℂ} {M δ : ℝ}
    (hC : C.IsHermitian) (hB : B.IsHermitian)
    (hCB : frobeniusNorm (C - B) ≤ M)
    (hV : frobeniusNorm (Vᴴ * V - 1) ≤ δ) (hδ : δ < 1)
    (hU_mem : U ∈ unitaryGroup ι ℂ) (hU_eq : V = U * CFC.sqrt (Vᴴ * V)) :
    (Uᴴ * C * U).IsHermitian ∧
      (Vᴴ * B * V).IsHermitian ∧
      (Uᴴ * C * U).charpoly = C.charpoly ∧
      l2OpNorm (Uᴴ * C * U - Vᴴ * B * V) ≤
        transformErrorBound M δ (frobeniusNorm B) (l2OpNorm V) := by
  have hUCU : (Uᴴ * C * U).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hC.eq, Matrix.mul_assoc]
  have hVBV : (Vᴴ * B * V).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hB.eq, Matrix.mul_assoc]
  have hcp : (Uᴴ * C * U).charpoly = C.charpoly := by
    have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU_mem
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  obtain ⟨_, U₀, ⟨_, hU₀_eq, hU₀_dist⟩, hU₀_uniq⟩ := polar_factor_perturbation V hV hδ
  have hU_dist : l2OpNorm (V - U) ≤ polarRadiusBound δ := by
    have hUU₀ : U = U₀ := by
      have hG : (Vᴴ * V).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
      have hG_herm := hG.isHermitian
      have hdiff_norm : l2OpNorm (Vᴴ * V - 1) ≤ δ :=
        (l2OpNorm_le_frobeniusNorm _).trans hV
      -- Use uniqueness from `polar_factor_perturbation`: since `U` and `U₀` both satisfy
      -- `V = U * √(Vᴴ V)` with `√(Vᴴ V)` invertible, `U = U₀`.
      have hV_unit : IsUnit V.det := (polar_factor_perturbation V hV hδ).1
      have hsq_unit : IsUnit (CFC.sqrt (Vᴴ * V)).det := by
        have hsq : (CFC.sqrt (Vᴴ * V)).det * (CFC.sqrt (Vᴴ * V)).det = (Vᴴ * V).det := by
          rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self _ hG.nonneg]
        have hGu : IsUnit (Vᴴ * V).det := by
          rw [Matrix.det_mul, Matrix.det_conjTranspose]
          exact (isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hV_unit))).mul
            hV_unit
        rw [← hsq] at hGu
        exact isUnit_of_mul_isUnit_left hGu
      exact ((Matrix.isUnit_iff_isUnit_det _).mpr hsq_unit).mul_right_cancel
        (hU_eq.symm.trans hU₀_eq)
    rwa [hUU₀]
  have hbound :
      l2OpNorm (Uᴴ * C * U - Vᴴ * B * V) ≤
        transformErrorBound M δ (frobeniusNorm B) (l2OpNorm V) := by
    open scoped Matrix.Norms.L2Operator in
    let u : unitary (Matrix ι ι ℂ) := ⟨U, hU_mem⟩
    let us : unitary (Matrix ι ι ℂ) := star u
    have hdecomp :
        Uᴴ * C * U - Vᴴ * B * V =
          Uᴴ * (C - B) * U + Uᴴ * B * (U - V) + (U - V)ᴴ * B * V := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_sub, Matrix.mul_assoc]
      abel
    have h1 : ‖Uᴴ * (C - B) * U‖ ≤ M := by
      have heq : ‖Uᴴ * (C - B) * U‖ = ‖C - B‖ := by
        rw [show Uᴴ = (us : Matrix ι ι ℂ) from rfl,
          show U = (u : Matrix ι ι ℂ) from rfl,
          CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      rw [heq]
      exact (l2OpNorm_le_frobeniusNorm (C - B)).trans hCB
    have hUV : ‖U - V‖ ≤ polarRadiusBound δ := by
      rw [norm_sub_rev]
      exact hU_dist
    have hB_le : ‖B‖ ≤ frobeniusNorm B := l2OpNorm_le_frobeniusNorm B
    have h2 : ‖Uᴴ * B * (U - V)‖ ≤ polarRadiusBound δ * frobeniusNorm B := by
      have heq : ‖Uᴴ * B * (U - V)‖ = ‖B * (U - V)‖ := by
        rw [Matrix.mul_assoc, show Uᴴ = (us : Matrix ι ι ℂ) from rfl,
          CStarRing.norm_coe_unitary_mul]
      rw [heq]
      calc
        ‖B * (U - V)‖ ≤ ‖B‖ * ‖U - V‖ := norm_mul_le _ _
        _ ≤ frobeniusNorm B * polarRadiusBound δ :=
              mul_le_mul hB_le hUV (norm_nonneg _) (frobeniusNorm_nonneg B)
        _ = polarRadiusBound δ * frobeniusNorm B := mul_comm _ _
    have h3 : ‖(U - V)ᴴ * B * V‖ ≤ polarRadiusBound δ * frobeniusNorm B * l2OpNorm V := by
      calc
        ‖(U - V)ᴴ * B * V‖ ≤ ‖(U - V)ᴴ * B‖ * ‖V‖ := norm_mul_le _ _
        _ ≤ (‖(U - V)ᴴ‖ * ‖B‖) * ‖V‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = (‖U - V‖ * ‖B‖) * l2OpNorm V := by
              rw [Matrix.l2_opNorm_conjTranspose]; rfl
        _ ≤ (polarRadiusBound δ * frobeniusNorm B) * l2OpNorm V :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hUV hB_le (norm_nonneg _)
                  (polarRadiusBound_nonneg ((l2OpNorm_nonneg _).trans
                    ((l2OpNorm_le_frobeniusNorm _).trans hV))))
                (l2OpNorm_nonneg V)
    rw [l2OpNorm, hdecomp, transformErrorBound]
    have htri1 := norm_add_le (Uᴴ * (C - B) * U + Uᴴ * B * (U - V)) ((U - V)ᴴ * B * V)
    have htri2 := norm_add_le (Uᴴ * (C - B) * U) (Uᴴ * B * (U - V))
    linarith
  exact ⟨hUCU, hVBV, hcp, hbound⟩

/-! ### Lemma A3: Rational `1 / e` bracket, entropy enclosure, and `atanh` log series -/

/-- Rational lower bound `367879 / 10^6 < 1 / e` used in Lemma A3. -/
noncomputable def invExpLower : ℝ := 367879 / 10 ^ 6

/-- Rational upper bound `1 / e < 367880 / 10^6` used in Lemma A3. -/
noncomputable def invExpUpper : ℝ := 367880 / 10 ^ 6

/-- Certified strict lower bound `367879 / 10^6 < 1 / e`. -/
lemma invExpLower_lt_exp_neg_one : invExpLower < Real.exp (-1) := by
  rw [invExpLower, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
  have hlt := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < 367879 / 10 ^ 6 := by norm_num
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  linarith

/-- Certified strict upper bound `1 / e < 367880 / 10^6`. -/
lemma exp_neg_one_lt_invExpUpper : Real.exp (-1) < invExpUpper := by
  rw [invExpUpper, Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 1)]
  have hgt := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) < 367880 / 10 ^ 6 := by norm_num
  have hmul := mul_lt_mul_of_pos_left hgt hpos
  linarith

/-- Binary entropy term `h(x) = -x log₂ x` (with `h(0) = h(1) = 0`). -/
noncomputable def binaryEntropyTerm (x : ℝ) : ℝ :=
  Real.negMulLog x / Real.log 2

/-- Lower entropy bound `h̲ = min(h(a), h(b))` on `[a, b] ⊆ [0, 1]` from Lemma A3. -/
noncomputable def entropyIntervalLower (a b : ℝ) : ℝ :=
  min (binaryEntropyTerm a) (binaryEntropyTerm b)

/-- Upper entropy bound `h̄` on `[a, b] ⊆ [0, 1]` from Lemma A3:
`h(b)` if `b ≤ 367879/10^6`, `h(a)` if `a ≥ 367880/10^6`, and `1` otherwise. -/
noncomputable def entropyIntervalUpper (a b : ℝ) : ℝ :=
  if b ≤ invExpLower then binaryEntropyTerm b
  else if invExpUpper ≤ a then binaryEntropyTerm a
  else 1

/-- Endpoint value `h(0) = 0`. -/
lemma binaryEntropyTerm_zero : binaryEntropyTerm 0 = 0 := by
  simp [binaryEntropyTerm]

/-- Endpoint value `h(1) = 0`. -/
lemma binaryEntropyTerm_one : binaryEntropyTerm 1 = 0 := by
  simp [binaryEntropyTerm]

/-- Midpoint value `h(1/2) = 1/2`. -/
lemma binaryEntropyTerm_half : binaryEntropyTerm (1 / 2) = 1 / 2 := by
  unfold binaryEntropyTerm
  rw [Real.negMulLog, one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- On a singleton interval `[a, a]`, `entropyIntervalLower a a = binaryEntropyTerm a`. -/
lemma entropyIntervalLower_self (a : ℝ) : entropyIntervalLower a a = binaryEntropyTerm a :=
  min_self _

/-- On a singleton interval `[a, a]` with `a ≤ 367879/10^6`,
`entropyIntervalUpper a a = binaryEntropyTerm a`. -/
lemma entropyIntervalUpper_self_of_le {a : ℝ} (ha : a ≤ 367879 / 10 ^ 6) :
    entropyIntervalUpper a a = binaryEntropyTerm a := by
  unfold entropyIntervalUpper invExpLower
  exact ite_eq_left ha

/-- On a singleton interval `[a, a]` with `a ≥ 367880/10^6`,
`entropyIntervalUpper a a = binaryEntropyTerm a`. -/
lemma entropyIntervalUpper_self_of_ge {a : ℝ} (ha : 367880 / 10 ^ 6 ≤ a) :
    entropyIntervalUpper a a = binaryEntropyTerm a := by
  unfold entropyIntervalUpper invExpLower invExpUpper
  have hnot : ¬(a ≤ 367879 / 10 ^ 6) := by linarith
  rw [ite_eq_right hnot, ite_eq_left ha]

private lemma strictMonoOn_negMulLog_Icc :
    StrictMonoOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) Real.continuous_negMulLog.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hderiv : deriv Real.negMulLog x = -Real.log x - 1 := by
    have h := (Real.hasDerivAt_negMulLog hx.1.ne').deriv
    linarith
  rw [hderiv]
  have hlt : Real.log x < -1 := by
    have := Real.log_lt_log hx.1 hx.2
    rwa [Real.log_exp] at this
  linarith

private lemma strictAntiOn_negMulLog_Icc :
    StrictAntiOn Real.negMulLog (Set.Icc (Real.exp (-1)) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) Real.continuous_negMulLog.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hxpos : 0 < x := (Real.exp_pos (-1)).trans hx.1
  have hderiv : deriv Real.negMulLog x = -Real.log x - 1 := by
    have h := (Real.hasDerivAt_negMulLog hxpos.ne').deriv
    linarith
  rw [hderiv]
  have hgt : -1 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos (-1)) hx.1
    rwa [Real.log_exp] at this
  linarith

/-- Uniform upper bound `h(x) = -x log₂ x ≤ 1` for all `x ∈ [0, 1]`. -/
lemma binaryEntropyTerm_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryEntropyTerm x ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax : Real.negMulLog x ≤ Real.negMulLog (Real.exp (-1)) := by
    by_cases hle : x ≤ Real.exp (-1)
    · exact strictMonoOn_negMulLog_Icc.monotoneOn ⟨hx0, hle⟩
        ⟨(Real.exp_pos _).le, le_rfl⟩ hle
    · have hge : Real.exp (-1) ≤ x := le_of_not_ge hle
      have hexp_le1 : Real.exp (-1) ≤ 1 := by
        have hlt := exp_neg_one_lt_invExpUpper
        rw [invExpUpper] at hlt
        linarith
      exact strictAntiOn_negMulLog_Icc.antitoneOn ⟨le_rfl, hexp_le1⟩ ⟨hge, hx1⟩ hge
  have hpeak : Real.negMulLog (Real.exp (-1)) = Real.exp (-1) := by
    rw [Real.negMulLog, Real.log_exp]
    ring
  rw [binaryEntropyTerm, div_le_one hlog2]
  have hexp_lt : Real.exp (-1) < Real.log 2 := by
    have h1 := exp_neg_one_lt_invExpUpper
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hgt := Real.log_two_gt_d9
      linarith
    rw [invExpUpper] at h1
    linarith
  linarith

/-- Single-point enclosure of Lemma A3: for `0 ≤ a ≤ x ≤ b ≤ 1`,
`entropyIntervalLower a b ≤ binaryEntropyTerm x ≤ entropyIntervalUpper a b`. -/
theorem binaryEntropyTerm_bounds_of_mem_Icc {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hax : a ≤ x) (hxb : x ≤ b) :
    entropyIntervalLower a b ≤ binaryEntropyTerm x ∧
      binaryEntropyTerm x ≤ entropyIntervalUpper a b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab : a ≤ b := hax.trans hxb
  constructor
  · -- Lower bound by concavity of `Real.negMulLog` on `[0, ∞)`.
    by_cases heq : a = b
    · have hxa : x = a := le_antisymm (heq ▸ hxb) hax
      simp [entropyIntervalLower, heq, hxa]
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hden : 0 < b - a := sub_pos.mpr hlt
      let t := (b - x) / (b - a)
      let s := (x - a) / (b - a)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb) hden.le
      have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hax) hden.le
      have hts : t + s = 1 := by
        dsimp only [t, s]
        rw [← add_div]
        have : b - x + (x - a) = b - a := by ring
        rw [this, div_self hden.ne']
      have hcomb : t * a + s * b = x := by
        dsimp only [t, s]
        field_simp [hden.ne']
        ring
      have hconc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr ha)
        (Set.mem_Ici.mpr (ha.trans hab)) ht hs hts
      simp only [smul_eq_mul] at hconc
      rw [hcomb] at hconc
      have hmin : min (Real.negMulLog a) (Real.negMulLog b) ≤ Real.negMulLog x := by
        have h1 : min (Real.negMulLog a) (Real.negMulLog b) =
            t * min (Real.negMulLog a) (Real.negMulLog b) +
              s * min (Real.negMulLog a) (Real.negMulLog b) := by
          rw [← add_mul, hts, one_mul]
        rw [h1]
        exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)).trans hconc
      unfold entropyIntervalLower binaryEntropyTerm
      rw [min_div_div_right hlog2.le]
      exact div_le_div_of_nonneg_right hmin hlog2.le
  · -- Upper bound by monotonicity on `[0, 1/e]` and `[1/e, 1]`, or the global cap `1`.
    unfold entropyIntervalUpper
    split_ifs with hb_lo ha_hi
    · have hle : b ≤ Real.exp (-1) := hb_lo.trans invExpLower_lt_exp_neg_one.le
      have hmono := strictMonoOn_negMulLog_Icc.monotoneOn
        ⟨ha.trans hax, hxb.trans hle⟩ ⟨ha.trans hab, hle⟩ hxb
      exact div_le_div_of_nonneg_right hmono hlog2.le
    · have hge : Real.exp (-1) ≤ a := exp_neg_one_lt_invExpUpper.le.trans ha_hi
      have hanti := strictAntiOn_negMulLog_Icc.antitoneOn
        ⟨hge, hab.trans hb⟩ ⟨hge.trans hax, hxb.trans hb⟩ hax
      exact div_le_div_of_nonneg_right hanti hlog2.le
    · exact binaryEntropyTerm_le_one (ha.trans hax) (hxb.trans hb)

/-- Eigenvalues of a positive semidefinite Hermitian matrix with trace at most `1` lie in
`[0, 1]`. -/
lemma eigenvalues_mem_Icc_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (htr : H.trace.re ≤ 1) (i : ι) :
    hH.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hH.eigenvalues_nonneg i, ?_⟩
  have hle : hH.isHermitian.eigenvalues i ≤ ∑ j : ι, hH.isHermitian.eigenvalues j :=
    Finset.single_le_sum (fun j _ ↦ hH.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hsum : ∑ j : ι, hH.isHermitian.eigenvalues j = H.trace.re := by
    have ht := hH.isHermitian.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re ht
    simpa [Complex.re_sum] using hre.symm
  linarith

/-- **Lemma A3 (`lem:entropy`)**: If a positive semidefinite matrix `H` of trace at most `1` has
its eigenvalues confined to pairwise disjoint clipped intervals `[a_c, b_c] ⊆ [0, 1]` containing
`k_c` eigenvalues each, then its von Neumann entropy (in bits) satisfies
`∑_c k_c h̲_c ≤ S(H) ≤ ∑_c k_c h̄_c`. -/
theorem vonNeumannEntropy_enclosure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    (a b : κ → ℝ) (k : κ → ℕ)
    (ha : ∀ c, 0 ≤ a c) (hb : ∀ c, b c ≤ 1)
    (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (Set.Icc (a c₁) (b c₁)) (Set.Icc (a c₂) (b c₂)))
    (hcov : ∀ i : ι, ∃ c : κ, hH.isHermitian.eigenvalues i ∈ Set.Icc (a c) (b c))
    (hcard : ∀ c : κ,
      (Finset.univ.filter fun i : ι ↦ hH.isHermitian.eigenvalues i ∈ Set.Icc (a c) (b c)).card =
        k c) :
    (∑ c : κ, (k c : ℝ) * entropyIntervalLower (a c) (b c)) ≤ Cslib.Quantum.vonNeumannEntropy H ∧
      Cslib.Quantum.vonNeumannEntropy H ≤
        ∑ c : κ, (k c : ℝ) * entropyIntervalUpper (a c) (b c) := by
  classical
  let compOf : ι → κ := fun i ↦ (hcov i).choose
  have hmem_comp (i : ι) : hH.isHermitian.eigenvalues i ∈ Set.Icc (a (compOf i)) (b (compOf i)) :=
    (hcov i).choose_spec
  have hfiber (c : κ) :
      Finset.univ.filter (fun i : ι ↦ compOf i = c) =
        Finset.univ.filter (fun i : ι ↦ hH.isHermitian.eigenvalues i ∈ Set.Icc (a c) (b c)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact hmem_comp i
    · intro hi
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hmem_comp i) hi
  have hS : Cslib.Quantum.vonNeumannEntropy H =
      ∑ c : κ, ∑ i ∈ Finset.univ.filter (fun i : ι ↦ compOf i = c),
        binaryEntropyTerm (hH.isHermitian.eigenvalues i) := by
    rw [vonNeumannEntropy_eq_sum_eigenvalues hH.isHermitian, Finset.sum_div]
    have hterm (x : ℝ) : Real.negMulLog x / Real.log 2 = binaryEntropyTerm x := rfl
    simp_rw [hterm]
    exact (Finset.sum_fiberwise_of_maps_to (g := compOf) (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hS]
  constructor
  · refine Finset.sum_le_sum fun c _ ↦ ?_
    have hle :
        ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ compOf i = c),
            entropyIntervalLower (a c) (b c) ≤
          ∑ i ∈ Finset.univ.filter (fun i : ι ↦ compOf i = c),
            binaryEntropyTerm (hH.isHermitian.eigenvalues i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [hfiber, Finset.mem_filter] at hi
      exact (binaryEntropyTerm_bounds_of_mem_Icc (ha c) (hb c) hi.2.1 hi.2.2).1
    simpa only [Finset.sum_const, nsmul_eq_mul, hfiber, hcard] using hle
  · refine Finset.sum_le_sum fun c _ ↦ ?_
    have hle :
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ compOf i = c),
            binaryEntropyTerm (hH.isHermitian.eigenvalues i) ≤
          ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ compOf i = c),
            entropyIntervalUpper (a c) (b c) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [hfiber, Finset.mem_filter] at hi
      exact (binaryEntropyTerm_bounds_of_mem_Icc (ha c) (hb c) hi.2.1 hi.2.2).2
    simpa only [Finset.sum_const, nsmul_eq_mul, hfiber, hcard] using hle

/-- **Directed rational logarithm series bound (Lemma A3 proof, general truncation `N`)**:
For any `v ≥ 1` (in particular `v ∈ [1, 2]`) and `t = (v - 1) / (v + 1)`, the remainder
`R = log v - 2 ∑_{k=0}^{N-1} t^{2k+1} / (2k+1)` satisfies
`0 ≤ R ≤ 2 t^{2N+1} / ((2N+1)(1 - t²))`. -/
theorem log_atanh_series_bounds (N : ℕ) {v : ℝ} (hv1 : 1 ≤ v) :
    let t := (v - 1) / (v + 1)
    let R := Real.log v - 2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
    0 ≤ R ∧ R ≤ 2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) := by
  intro t R
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlogv : Real.log v = Real.log (1 + t) - Real.log (1 - t) := by
    have h1t : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have hv_eq : v = (1 + t) / (1 - t) := by
      dsimp only [t]
      have hv_pos : (0 : ℝ) < v + 1 := by linarith
      field_simp [hv_pos.ne']
      ring
    rw [hv_eq, Real.log_div h1t.ne' h1mt.ne']
  let g : ℝ → ℝ := fun u ↦
    Real.log (1 + u) - Real.log (1 - u) -
      2 * ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * u ^ (2 * N) / (1 - u ^ 2)) u := by
    intro u hu
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h1mu : 1 - u ≠ 0 := by linarith [hu.2, ht1]
    have h1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1u
    have h2 : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - u)) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).log h1mu
    have hterm (k : ℕ) :
        HasDerivAt (fun x ↦ x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (u ^ (2 * k)) u := by
      have hp := hasDerivAt_pow (2 * k + 1) u
      have hdiv := hp.div_const (2 * k + 1 : ℝ)
      have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
      convert hdiv using 1
      push_cast
      field_simp [hne]
    have hsum : HasDerivAt
        (fun x ↦ 2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        (2 * ∑ k ∈ Finset.range N, u ^ (2 * k)) u :=
      (HasDerivAt.fun_sum fun k _ ↦ hterm k).const_mul 2
    have hcomb := (h1.sub h2).sub hsum
    have hgeom : (∑ k ∈ Finset.range N, u ^ (2 * k)) * (1 - u ^ 2) = 1 - u ^ (2 * N) := by
      have hsq (k : ℕ) : u ^ (2 * k) = (u ^ 2) ^ k := by rw [← pow_mul]
      simp_rw [hsq]
      exact geom_sum_mul_neg (u ^ 2) N
    have h1mu2 : 1 - u ^ 2 ≠ 0 := by
      have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [this]
      exact mul_ne_zero h1mu h1u
    have hval :
        1 / (1 + u) - (-1) / (1 - u) - 2 * ∑ k ∈ Finset.range N, u ^ (2 * k) =
          2 * u ^ (2 * N) / (1 - u ^ 2) := by
      have hfrac : 1 / (1 + u) - (-1) / (1 - u) = 2 / (1 - u ^ 2) := by
        field_simp [h1u, h1mu, h1mu2]
        ring
      rw [hfrac]
      have hmul_eq :
          (2 / (1 - u ^ 2) - 2 * ∑ k ∈ Finset.range N, u ^ (2 * k)) * (1 - u ^ 2) =
            2 * u ^ (2 * N) := by
        rw [sub_mul, div_mul_cancel₀ _ h1mu2, mul_assoc, hgeom]
        ring
      exact (eq_div_iff h1mu2).mpr hmul_eq
    convert hcomb using 1
    exact hval.symm
  have hR_eq : R = g t := by simp [R, g, hlogv]
  have hg0 : g 0 = 0 := by simp [g]
  rw [hR_eq]
  constructor
  · have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu ↦
          (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hg_deriv u hu').deriv]
        have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2, ht1]
        have hnum : 0 ≤ 2 * u ^ (2 * N) := mul_nonneg (by norm_num) (pow_nonneg hu'.1 _)
        exact div_nonneg hnum h1mu2.le
    rw [← hg0]
    exact hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  · let upper : ℝ → ℝ := fun u ↦ 2 * u ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2))
    have hupper_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt upper (2 * u ^ (2 * N) / (1 - t ^ 2)) u := by
      intro u _
      have hp := ((hasDerivAt_pow (2 * N + 1) u).const_mul 2).div_const
        ((2 * N + 1 : ℝ) * (1 - t ^ 2))
      have hne : (2 * N + 1 : ℝ) ≠ 0 := by positivity
      have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht0, ht1]
      convert hp using 1
      push_cast
      field_simp [hne, h1mt2]
    have hmono : MonotoneOn (fun u ↦ upper u - g u) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun u hu ↦
          ((hupper_deriv u hu).fun_sub (hg_deriv u hu)).continuousAt.continuousWithinAt
      · exact fun u hu ↦
          ((hupper_deriv u (interior_subset hu)).fun_sub
            (hg_deriv u (interior_subset hu))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [((hupper_deriv u hu').fun_sub (hg_deriv u hu')).deriv]
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht1]
        have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2, ht1]
        have hle_den : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        have hnum : 0 ≤ 2 * u ^ (2 * N) := mul_nonneg (by norm_num) (pow_nonneg hu'.1 _)
        have hdiv : 2 * u ^ (2 * N) / (1 - u ^ 2) ≤ 2 * u ^ (2 * N) / (1 - t ^ 2) :=
          div_le_div_of_nonneg_left hnum h1mt2 hle_den
        linarith
    have h0 : upper 0 - g 0 = 0 := by simp [upper, hg0]
    have hge : upper 0 - g 0 ≤ upper t - g t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [h0] at hge
    dsimp only [upper] at hge
    linarith

/-- **Directed rational logarithm series bound (`N = 96`, Lemma A3 proof)**:
For any `v ≥ 1` (in particular `v ∈ [1, 2]`) and `t = (v - 1) / (v + 1)`,
`0 ≤ log v - 2 ∑_{k=0}^{95} t^{2k+1}/(2k+1) ≤ 2 t^{193} / (193 (1 - t²))`. -/
theorem log_atanh_series_bounds_96 {v : ℝ} (hv1 : 1 ≤ v) :
    let t := (v - 1) / (v + 1)
    let R := Real.log v - 2 * ∑ k ∈ Finset.range 96, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
    0 ≤ R ∧ R ≤ 2 * t ^ 193 / (193 * (1 - t ^ 2)) := by
  have h := log_atanh_series_bounds 96 hv1
  dsimp only at h ⊢
  refine ⟨h.1, ?_⟩
  convert h.2 using 2
  norm_num

end Papers.arxiv_2608_15870
