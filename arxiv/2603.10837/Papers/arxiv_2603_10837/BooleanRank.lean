module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliann Geraci, Alexander B. Kunin,
   Alexandra Seceleanu, "Adjoints of Morphisms of Neural Codes", arXiv:2603.10837,
   https://arxiv.org/abs/2603.10837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10837.AdjointsCovering
public import Papers.arxiv_2603_10837.GaloisMatrices

/-!
# Boolean Rank, Redundancy Bounds, and Monomial Rank

Formalization of Section 6 (excluding Theorem 6.5) of `arXiv:2603.10837v1` under standard Lean
axioms:

* Boolean rank `boolRank` and code invariance `codeBoolRank`, together with the BMF-factorization
  bridge (`isBMF_of_isHMaximal_factorization`, `isFactor_of_boolRankFactorization`).
* Example 6.1 (`ex:isomorphicnotbrank`): isomorphic codes `example61CodeC'` and `example61CodeC`
  with `codeBoolRank example61CodeC = 2` and `codeBoolRank example61CodeC' = 3`.
* Lemma 6.2 (`lem:reducedminimumrank`): `codeBoolRank (reducedCode C) ≤ codeBoolRank C`.
* Lemma 6.3 (`lem:redundancylemma`, Redundancy Lemma): characterization of redundancy via minimal
  generators and `neuronRoot C i \ {i}`.
* Lemma 6.4 (`lem:redundancybound`): upper bound `brank(C) ≤ brank(ρ(C)) + k` in terms of the
  number `k` of redundant neurons.
* Monomial rank `monomialRank` and Theorem 6.6 (`thm:monomialrankbound`):
  `monomialRank C ≤ codeBoolRank C`.

## Source correspondence

Corresponds to Section 6 (Example 6.1 through Lemma 6.4, monomial rank, and Theorem 6.6) of
`arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

open scoped Papers.arxiv_2603_10837

/-! ### Boolean rank and code invariance -/

/-- A `BoolSemifield` matrix `M` has a rank-`r` Boolean factorization if `M = V * H` for
matrices `V` (`m × r`) and `H` (`r × n`). -/
def IsBoolRankFactorization {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield)
    (r : ℕ) : Prop :=
  ∃ (V : Matrix (Fin m) (Fin r) BoolSemifield) (H : Matrix (Fin r) (Fin n) BoolSemifield),
    M = V * H

theorem isBoolRankFactorization_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) BoolSemifield}
    {r : ℕ} :
    IsBoolRankFactorization M r ↔
      ∃ (V : Matrix (Fin m) (Fin r) BoolSemifield)
        (H : Matrix (Fin r) (Fin n) BoolSemifield), M = V * H := by
  rw [IsBoolRankFactorization]

theorem isBoolRankFactorization_mono {m n : ℕ} {M : Matrix (Fin m) (Fin n) BoolSemifield}
    {k r : ℕ} (hkr : k ≤ r) (hk : IsBoolRankFactorization M k) :
    IsBoolRankFactorization M r := by
  classical
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp hk
  let V' : Matrix (Fin m) (Fin r) BoolSemifield :=
    fun i j ↦ if hj : j.1 < k then V i ⟨j.1, hj⟩ else 0
  let H' : Matrix (Fin r) (Fin n) BoolSemifield :=
    fun j l ↦ if hj : j.1 < k then H ⟨j.1, hj⟩ l else 0
  refine isBoolRankFactorization_iff.mpr ⟨V', H', Matrix.ext fun i l ↦ ?_⟩
  rw [hprod, Matrix.mul_apply, Matrix.mul_apply]
  have himg : ∑ j ∈ Finset.univ.image (Fin.castLE hkr), V' i j * H' j l =
      ∑ a : Fin k, V i a * H a l := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hkr hab)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [V', H', a.isLt]
  rw [← himg]
  refine Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hkr)))
    fun j _ hj ↦ ?_
  have hnk : ¬ j.1 < k := fun hjk ↦
    hj (Finset.mem_image.mpr ⟨(⟨j.1, hjk⟩ : Fin k), Finset.mem_univ _, Fin.ext rfl⟩)
  simp [V', H', hnk]

theorem exists_boolRankFactorization_rows {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    IsBoolRankFactorization M m :=
  isBoolRankFactorization_iff.mpr ⟨1, M, (Matrix.one_mul M).symm⟩

theorem exists_boolRankFactorization_cols {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    IsBoolRankFactorization M n :=
  isBoolRankFactorization_iff.mpr ⟨M, 1, (Matrix.mul_one M).symm⟩

theorem exists_boolRankFactorization_min {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    IsBoolRankFactorization M (min m n) := by
  rcases le_total m n with h | h
  · rw [min_eq_left h]; exact exists_boolRankFactorization_rows M
  · rw [min_eq_right h]; exact exists_boolRankFactorization_cols M

/-- The Boolean rank of a `BoolSemifield` matrix `M`, defined as the smallest `r` for which
`M` admits a rank-`r` Boolean factorization. -/
noncomputable def boolRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) : ℕ :=
  @Nat.find (IsBoolRankFactorization M) (Classical.decPred _)
    ⟨min m n, exists_boolRankFactorization_min M⟩

theorem boolRank_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    boolRank M = @Nat.find (IsBoolRankFactorization M) (Classical.decPred _)
      ⟨min m n, exists_boolRankFactorization_min M⟩ := by
  rw [boolRank]

theorem boolRank_spec {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    IsBoolRankFactorization M (boolRank M) := by
  rw [boolRank_def]
  exact @Nat.find_spec (IsBoolRankFactorization M) (Classical.decPred _)
    ⟨min m n, exists_boolRankFactorization_min M⟩

theorem boolRank_le_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) BoolSemifield} {r : ℕ} :
    boolRank M ≤ r ↔ IsBoolRankFactorization M r := by
  refine ⟨fun h ↦ isBoolRankFactorization_mono h (boolRank_spec M), fun h ↦ ?_⟩
  rw [boolRank_def]
  exact @Nat.find_min' (IsBoolRankFactorization M) (Classical.decPred _)
    ⟨min m n, exists_boolRankFactorization_min M⟩ r h

theorem boolRank_le_rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    boolRank M ≤ m :=
  boolRank_le_iff.mpr (exists_boolRankFactorization_rows M)

theorem boolRank_le_cols {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    boolRank M ≤ n :=
  boolRank_le_iff.mpr (exists_boolRankFactorization_cols M)

theorem boolRank_le_min {m n : ℕ} (M : Matrix (Fin m) (Fin n) BoolSemifield) :
    boolRank M ≤ min m n :=
  boolRank_le_iff.mpr (exists_boolRankFactorization_min M)

private theorem boolRank_le_of_matrixCode_subset {m₁ m₂ n : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin n) BoolSemifield}
    {M₂ : Matrix (Fin m₂) (Fin n) BoolSemifield} (hsub : matrixCode M₂ ⊆ matrixCode M₁) :
    boolRank M₂ ≤ boolRank M₁ := by
  classical
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_spec M₁)
  have hex : ∀ i : Fin m₂, ∃ j : Fin m₁, M₂ i = M₁ j := fun i ↦ by
    have hmem : boolVecSupport (M₂ i) ∈ matrixCode M₁ :=
      hsub (mem_matrixCode_iff.mpr ⟨i, rfl⟩)
    obtain ⟨j, hj⟩ := mem_matrixCode_iff.mp hmem
    refine ⟨j, ?_⟩
    rw [← codewordBoolVec_boolVecSupport (M₂ i), ← codewordBoolVec_boolVecSupport (M₁ j), hj]
  choose σ hσ using hex
  let V' : Matrix (Fin m₂) (Fin (boolRank M₁)) BoolSemifield := fun i j ↦ V (σ i) j
  refine boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr ⟨V', H, Matrix.ext fun i k ↦ ?_⟩)
  calc
    M₂ i k = M₁ (σ i) k := congrFun (hσ i) k
    _ = (V * H) (σ i) k := congrFun (congrFun hprod (σ i)) k
    _ = (V' * H) i k := by rw [Matrix.mul_apply, Matrix.mul_apply]

theorem boolRank_eq_of_representsCode {m₁ m₂ n : ℕ} {C : NeuralCode n}
    {M₁ : Matrix (Fin m₁) (Fin n) BoolSemifield}
    {M₂ : Matrix (Fin m₂) (Fin n) BoolSemifield}
    (h₁ : RepresentsCode M₁ C) (h₂ : RepresentsCode M₂ C) :
    boolRank M₁ = boolRank M₂ := by
  have h12 : matrixCode M₁ = matrixCode M₂ :=
    (representsCode_iff.mp h₁).trans (representsCode_iff.mp h₂).symm
  exact le_antisymm
    (boolRank_le_of_matrixCode_subset h12.subset)
    (boolRank_le_of_matrixCode_subset h12.symm.subset)

/-- The Boolean rank of a combinatorial neural code `C`, defined as the Boolean rank of any
`BoolSemifield` matrix representing `C`. -/
noncomputable def codeBoolRank {n : ℕ} (C : NeuralCode n) : ℕ :=
  boolRank (Classical.choose (exists_representsCode C))

theorem codeBoolRank_def {n : ℕ} (C : NeuralCode n) :
    codeBoolRank C = boolRank (Classical.choose (exists_representsCode C)) := by
  rw [codeBoolRank]

theorem codeBoolRank_eq_boolRank_of_representsCode {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} (hM : RepresentsCode M C) :
    codeBoolRank C = boolRank M := by
  rw [codeBoolRank_def]
  exact boolRank_eq_of_representsCode (Classical.choose_spec (exists_representsCode C)) hM

theorem codeBoolRank_le_min {n : ℕ} (C : NeuralCode n) :
    codeBoolRank C ≤ min C.card n := by
  rw [codeBoolRank_def]
  exact boolRank_le_min _

/-! ### BMF-factorization bridge -/

theorem isBMF_of_isHMaximal_factorization {m r n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} {V : Matrix (Fin m) (Fin r) BoolSemifield}
    {H : Matrix (Fin r) (Fin n) BoolSemifield} (hM : RepresentsCode M C)
    (hprod : M = V * H) (hmax : IsHMaximal V H) :
    ∃ f : CodeMorphism C (matrixCode V),
      IsBMF f ∧ Function.Bijective f ∧
        ∀ row : Fin m,
          (f ⟨boolVecSupport (M row), (mem_code_iff_exists_row hM).mpr ⟨row, rfl⟩⟩).1 =
            boolVecSupport (V row) := by
  rcases representsCode_iff.mp hM with rfl
  obtain ⟨f, hfrow⟩ := exists_morphism_of_isHMaximal hprod hmax
  have hsurj : Function.Surjective f := fun ⟨d, hd⟩ ↦ by
    obtain ⟨row, rfl⟩ := mem_matrixCode_iff.mp hd
    exact ⟨⟨boolVecSupport (M row), mem_matrixCode_iff.mpr ⟨row, rfl⟩⟩,
      Subtype.ext (hfrow row)⟩
  have hinj : Function.Injective f := fun c₁ c₂ hfc ↦ by
    obtain ⟨r₁, hr₁⟩ := mem_matrixCode_iff.mp c₁.2
    obtain ⟨r₂, hr₂⟩ := mem_matrixCode_iff.mp c₂.2
    have hV : boolVecSupport (V r₁) = boolVecSupport (V r₂) := by
      have hc₁ : c₁ = ⟨boolVecSupport (M r₁), mem_matrixCode_iff.mpr ⟨r₁, rfl⟩⟩ :=
        Subtype.ext hr₁.symm
      have hc₂ : c₂ = ⟨boolVecSupport (M r₂), mem_matrixCode_iff.mpr ⟨r₂, rfl⟩⟩ :=
        Subtype.ext hr₂.symm
      have hf12 : (f c₁).1 = (f c₂).1 := congrArg Subtype.val hfc
      rw [hc₁, hc₂, hfrow r₁, hfrow r₂] at hf12
      exact hf12
    have hVr : V r₁ = V r₂ := by
      rw [← codewordBoolVec_boolVecSupport (V r₁), ← codewordBoolVec_boolVecSupport (V r₂), hV]
    have hMr : M r₁ = M r₂ := funext fun k ↦ by
      rw [hprod, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [congrFun hVr j]
    exact Subtype.ext (by rw [← hr₁, ← hr₂, hMr])
  have hHsub : ∀ j : Fin r,
      boolVecSupport (H j) ⊆ codeRoot (f.preimage (simpleTrunk (matrixCode V) j)) := by
    intro j i hi
    refine mem_codeRoot_iff.mpr fun σ hσ ↦ ?_
    obtain ⟨hσM, hσj⟩ := CodeMorphism.mem_preimage_iff.mp hσ
    obtain ⟨row, rfl⟩ := mem_matrixCode_iff.mp hσM
    have hVj : j ∈ boolVecSupport (V row) := by
      rw [← hfrow row]
      exact (mem_simpleTrunk_iff.mp hσj).2
    rw [mem_boolVecSupport_iff] at hi hVj ⊢
    rw [hprod, Matrix.mul_apply, boolSemifield_sum_eq_one_iff]
    exact ⟨j, Finset.mem_univ j, (boolSemifield_mul_eq_one_iff _ _).mpr ⟨hVj, hi⟩⟩
  have hadj : ∀ c : matrixCode M, canonicalAdjoint f (f c) = c.1 := fun c ↦ by
    refine Finset.Subset.antisymm ?_ ?_
    · intro i hi
      rw [canonicalAdjoint_def, Finset.mem_biUnion] at hi
      obtain ⟨j, hj, hij⟩ := hi
      have hpre : c.1 ∈ f.preimage (simpleTrunk (matrixCode V) j) :=
        CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(f c).2, hj⟩)
      exact (mem_codeRoot_iff.mp hij) c.1 hpre
    · intro i hi
      obtain ⟨row, hrow⟩ := mem_matrixCode_iff.mp c.2
      have hMi : M row i = 1 := (mem_boolVecSupport_iff _ _).mp (hrow.symm ▸ hi)
      rw [hprod, Matrix.mul_apply, boolSemifield_sum_eq_one_iff] at hMi
      obtain ⟨j, _, hj⟩ := hMi
      obtain ⟨hVj, hHj⟩ := (boolSemifield_mul_eq_one_iff _ _).mp hj
      have hjfc : j ∈ (f c).1 := by
        have hc_eq : c = ⟨boolVecSupport (M row), mem_matrixCode_iff.mpr ⟨row, rfl⟩⟩ :=
          Subtype.ext hrow.symm
        rw [hc_eq, hfrow row, mem_boolVecSupport_iff]
        exact hVj
      rw [canonicalAdjoint_def, Finset.mem_biUnion]
      exact ⟨j, hjfc, hHsub j ((mem_boolVecSupport_iff _ _).mpr hHj)⟩
  refine ⟨f, isBMF_iff.mpr ⟨hsurj, hadj⟩, ⟨hinj, hsurj⟩, fun row ↦ hfrow row⟩

theorem isFactor_of_boolRankFactorization {m r n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} {V : Matrix (Fin m) (Fin r) BoolSemifield}
    {H : Matrix (Fin r) (Fin n) BoolSemifield} (hM : RepresentsCode M C)
    (hprod : M = V * H) :
    ∃ f : CodeMorphism C (matrixCode (boolMatrixResidual M H)),
      IsBMF f ∧ Function.Bijective f := by
  have hprod' : M = boolMatrixResidual M H * H :=
    (exists_boolMatrix_mul_eq_iff_residual M H).mp ⟨V, hprod⟩
  have hmax' : IsHMaximal (boolMatrixResidual M H) H := by
    rw [isHMaximal_iff, ← hprod']
  obtain ⟨f, hbmf, hbij, _⟩ := isBMF_of_isHMaximal_factorization hM hprod' hmax'
  exact ⟨f, hbmf, hbij⟩

/-- Every BMF `f : C → D` yields a Boolean matrix factorization of any matrix representing `C`,
with right factor `repMatrixOfTuple (canonicalRep f)` and left factor the corresponding Boolean
matrix residual. -/
theorem mul_repMatrixOfTuple_canonicalRep_eq_of_isBMF {m n k : ℕ} {C : NeuralCode n}
    {D : NeuralCode k} {Cmat : Matrix (Fin m) (Fin n) BoolSemifield} (hC : RepresentsCode Cmat C)
    {f : CodeMorphism C D} (hf : IsBMF f) :
    Cmat = boolMatrixResidual Cmat (repMatrixOfTuple (canonicalRep f)) *
      repMatrixOfTuple (canonicalRep f) := by
  let H : Matrix (Fin k) (Fin n) BoolSemifield := repMatrixOfTuple (canonicalRep f)
  let V : Matrix (Fin m) (Fin k) BoolSemifield := fun row ↦
    codewordBoolVec (f ⟨boolVecSupport (Cmat row),
      (mem_code_iff_exists_row hC).mpr ⟨row, rfl⟩⟩).1
  have hprod : Cmat = V * H := by
    refine Matrix.ext fun row i ↦ ?_
    let c : C := ⟨boolVecSupport (Cmat row), (mem_code_iff_exists_row hC).mpr ⟨row, rfl⟩⟩
    have hVH_row : (V * H) row = galoisLowerVec H (V row) := by
      ext j
      rw [Matrix.mul_apply, galoisLowerVec_apply]
    have hsupp : boolVecSupport ((V * H) row) = boolVecSupport (Cmat row) := by
      rw [hVH_row, boolVecSupport_galoisLowerVec]
      have hVsupp : boolVecSupport (V row) = (f c).1 := boolVecSupport_codewordBoolVec _
      rw [hVsupp, galoisLower_def]
      have hbi : (f c).1.biUnion (fun j ↦ boolVecSupport (H j)) = canonicalAdjoint f (f c) := by
        rw [canonicalAdjoint_def]
        refine Finset.biUnion_congr rfl fun j _ ↦ ?_
        rw [boolVecSupport_repMatrixOfTuple_row, canonicalRep_def]
      rw [hbi, (isBMF_iff.mp hf).2 c]
    have hrow_eq : Cmat row = (V * H) row := by
      rw [← codewordBoolVec_boolVecSupport (Cmat row),
        ← codewordBoolVec_boolVecSupport ((V * H) row), hsupp]
    exact congrFun hrow_eq i
  exact (exists_boolMatrix_mul_eq_iff_residual Cmat H).mp ⟨V, hprod⟩

/-- A BMF `f : C → D` onto a code on `k` neurons produces a rank-`k` Boolean factorization of any
matrix representing `C`. -/
theorem isBoolRankFactorization_of_isBMF {m n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    {Cmat : Matrix (Fin m) (Fin n) BoolSemifield} (hC : RepresentsCode Cmat C)
    {f : CodeMorphism C D} (hf : IsBMF f) : IsBoolRankFactorization Cmat k :=
  isBoolRankFactorization_iff.mpr
    ⟨boolMatrixResidual Cmat (repMatrixOfTuple (canonicalRep f)),
      repMatrixOfTuple (canonicalRep f),
      mul_repMatrixOfTuple_canonicalRep_eq_of_isBMF hC hf⟩

/-- If `f : C → D` is a BMF onto a code on `k` neurons, then `codeBoolRank C ≤ k`. -/
theorem codeBoolRank_le_of_isBMF {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    {f : CodeMorphism C D} (hf : IsBMF f) : codeBoolRank C ≤ k := by
  let M := Classical.choose (exists_representsCode C)
  have hM : RepresentsCode M C := Classical.choose_spec (exists_representsCode C)
  rw [codeBoolRank_eq_boolRank_of_representsCode hM, boolRank_le_iff]
  exact isBoolRankFactorization_of_isBMF hM hf

/-- If `D` on `k` neurons is a factor of `C`, then `codeBoolRank C ≤ k`. -/
theorem codeBoolRank_le_of_isFactor {k n : ℕ} {D : NeuralCode k} {C : NeuralCode n}
    (h : IsFactor D C) : codeBoolRank C ≤ k := by
  obtain ⟨_, hf⟩ := isFactor_iff.mp h
  exact codeBoolRank_le_of_isBMF hf

/-- Non-degenerate joint-hypothesis witness instantiating `isBMF_of_isHMaximal_factorization` on
`exampleMat1 = exampleMatV₁ * exampleMatH` and `exampleCode1`. -/
theorem isBMF_exampleMat1_V₁ :
    ∃ f : CodeMorphism exampleCode1 (matrixCode exampleMatV₁),
      IsBMF f ∧ Function.Bijective f ∧
        ∀ row : Fin 7,
          (f ⟨boolVecSupport (exampleMat1 row),
            (mem_code_iff_exists_row representsCode_exampleMat1).mpr ⟨row, rfl⟩⟩).1 =
            boolVecSupport (exampleMatV₁ row) :=
  isBMF_of_isHMaximal_factorization representsCode_exampleMat1 exampleMat1_eq_V₁_mul_H
    isHMaximal_exampleMatV₁

/-! ### Example 6.1 (`ex:isomorphicnotbrank`) -/

/-- The 2-neuron full code `{∅, {0}, {1}, {0, 1}}`. -/
def example61CodeC : NeuralCode 2 := {∅, {0}, {1}, {0, 1}}

theorem example61CodeC_def : example61CodeC = {∅, {0}, {1}, {0, 1}} := by rw [example61CodeC]

theorem mem_example61CodeC_iff {c : Finset (Fin 2)} :
    c ∈ example61CodeC ↔ c = ∅ ∨ c = {0} ∨ c = {1} ∨ c = {0, 1} := by
  simp [example61CodeC]

/-- The 3-neuron code `{∅, {0}, {1}, {0, 1, 2}}`, isomorphic to `example61CodeC` via neuron `2`
redundant to `{0, 1}`. -/
def example61CodeC' : NeuralCode 3 := {∅, {0}, {1}, {0, 1, 2}}

theorem example61CodeC'_def : example61CodeC' = {∅, {0}, {1}, {0, 1, 2}} := by
  rw [example61CodeC']

theorem mem_example61CodeC'_iff {c : Finset (Fin 3)} :
    c ∈ example61CodeC' ↔ c = ∅ ∨ c = {0} ∨ c = {1} ∨ c = {0, 1, 2} := by
  simp [example61CodeC']

theorem isRedundantTo_example61CodeC' : IsRedundantTo example61CodeC' 2 {0, 1} := by
  refine isRedundantTo_iff.mpr ⟨by decide, ?_⟩
  ext c
  rw [mem_simpleTrunk_iff, mem_trunk_iff, mem_example61CodeC'_iff]
  constructor <;> rintro ⟨hc, hcond⟩ <;> refine ⟨hc, ?_⟩ <;>
    rcases hc with rfl | rfl | rfl | rfl <;> revert hcond <;> decide

private theorem deleteNeuron_example61CodeC' :
    deleteNeuron example61CodeC' 2 = example61CodeC := by
  ext c
  have hdw : ∀ s : Finset (Fin 3),
      deleteNeuronWord 2 s = Finset.univ.filter (fun j : Fin 2 ↦ (2 : Fin 3).succAbove j ∈ s) :=
    fun s ↦ Finset.ext fun j ↦ by simp [mem_deleteNeuronWord_iff]
  rw [mem_deleteNeuron_iff, mem_example61CodeC_iff]
  simp_rw [hdw]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases mem_example61CodeC'_iff.mp hd with rfl | rfl | rfl | rfl <;> decide
  · intro hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨∅, mem_example61CodeC'_iff.mpr (Or.inl rfl), by decide⟩
    · exact ⟨{0}, mem_example61CodeC'_iff.mpr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨{1}, mem_example61CodeC'_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
    · exact ⟨{0, 1, 2}, mem_example61CodeC'_iff.mpr (Or.inr (Or.inr (Or.inr rfl))), by decide⟩

theorem codesIso_example61 : CodesIso example61CodeC' example61CodeC := by
  have hred : IsRedundantNeuron example61CodeC' 2 :=
    isRedundantNeuron_iff.mpr ⟨{0, 1}, isRedundantTo_example61CodeC'⟩
  have hdel : deleteNeuron example61CodeC' 2 = example61CodeC := deleteNeuron_example61CodeC'
  exact codesIso_iff.mpr ⟨hdel ▸ deleteNeuronIso_of_redundant example61CodeC' 2 hred⟩

theorem codeBoolRank_example61CodeC : codeBoolRank example61CodeC = 2 := by
  let M : Matrix (Fin 4) (Fin 2) BoolSemifield :=
    Matrix.of ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]
  have hM : RepresentsCode M example61CodeC := by
    rw [representsCode_iff, matrixCode_def]
    ext c
    have hrow : ∀ r : Fin 4, boolVecSupport (M r) = ![∅, {0}, {1}, {0, 1}] r := by
      intro r; ext i; rw [mem_boolVecSupport_iff]
      fin_cases r <;> fin_cases i <;> simp [M]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [mem_example61CodeC_iff]
    tauto
  rw [codeBoolRank_eq_boolRank_of_representsCode hM]
  refine le_antisymm (boolRank_le_cols M) ?_
  by_contra hlt
  have hle1 : boolRank M ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_le_iff.mp hle1)
  have h10 : M 1 0 = 1 := by simp [M]
  have h11 : M 1 1 = 0 := by simp [M]
  have h21 : M 2 1 = 1 := by simp [M]
  rw [hprod, Matrix.mul_apply, Fin.sum_univ_one, boolSemifield_mul_eq_one_iff] at h10 h21
  rw [hprod, Matrix.mul_apply, Fin.sum_univ_one, boolSemifield_mul_eq_zero_iff] at h11
  rcases h11 with hv | hh
  · exact boolSemifield_zero_ne_one (hv.symm.trans h10.1)
  · exact boolSemifield_zero_ne_one (hh.symm.trans h21.2)

theorem codeBoolRank_example61CodeC' : codeBoolRank example61CodeC' = 3 := by
  let M' : Matrix (Fin 4) (Fin 3) BoolSemifield :=
    Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 1]]
  have hM' : RepresentsCode M' example61CodeC' := by
    rw [representsCode_iff, matrixCode_def]
    ext c
    have hrow : ∀ r : Fin 4, boolVecSupport (M' r) = ![∅, {0}, {1}, {0, 1, 2}] r := by
      intro r; ext i; rw [mem_boolVecSupport_iff]
      fin_cases r <;> fin_cases i <;> simp [M']
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [mem_example61CodeC'_iff]
    tauto
  rw [codeBoolRank_eq_boolRank_of_representsCode hM']
  refine le_antisymm (boolRank_le_cols M') ?_
  by_contra hlt
  have hle2 : boolRank M' ≤ 2 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_le_iff.mp hle2)
  have h10 : M' 1 0 = 1 := by simp [M']
  have h11 : M' 1 1 = 0 := by simp [M']
  have h12 : M' 1 2 = 0 := by simp [M']
  have h20 : M' 2 0 = 0 := by simp [M']
  have h21 : M' 2 1 = 1 := by simp [M']
  have h22 : M' 2 2 = 0 := by simp [M']
  have h32 : M' 3 2 = 1 := by simp [M']
  rw [hprod, Matrix.mul_apply, boolSemifield_sum_eq_one_iff] at h10 h21 h32
  rw [hprod, Matrix.mul_apply, Finset.sum_eq_zero_iff_of_isZeroSumFree] at h11 h12 h20 h22
  obtain ⟨j₁, _, hj₁⟩ := h10
  obtain ⟨hV1, hH10⟩ := (boolSemifield_mul_eq_one_iff _ _).mp hj₁
  obtain ⟨j₂, _, hj₂⟩ := h21
  obtain ⟨hV2, hH21⟩ := (boolSemifield_mul_eq_one_iff _ _).mp hj₂
  have hH12 : H j₁ 2 = 0 := by
    have h0 := (boolSemifield_mul_eq_zero_iff _ _).mp (h12 j₁ (Finset.mem_univ _))
    exact h0.resolve_left fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hV1)
  have hH20 : H j₂ 0 = 0 := by
    have h0 := (boolSemifield_mul_eq_zero_iff _ _).mp (h20 j₂ (Finset.mem_univ _))
    exact h0.resolve_left fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hV2)
  have hH22 : H j₂ 2 = 0 := by
    have h0 := (boolSemifield_mul_eq_zero_iff _ _).mp (h22 j₂ (Finset.mem_univ _))
    exact h0.resolve_left fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hV2)
  have hne : j₁ ≠ j₂ := fun heq ↦
    boolSemifield_zero_ne_one (hH20.symm.trans (heq ▸ hH10))
  obtain ⟨j₃, _, hj₃⟩ := h32
  have hH32 := (boolSemifield_mul_eq_one_iff _ _).mp hj₃
  have hj_cases : j₃ = j₁ ∨ j₃ = j₂ := by
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> simp_all
  rcases hj_cases with rfl | rfl
  · exact boolSemifield_zero_ne_one (hH12.symm.trans hH32.2)
  · exact boolSemifield_zero_ne_one (hH22.symm.trans hH32.2)

/-! ### Lemma 6.2 (`lem:reducedminimumrank`) -/

theorem codeBoolRank_reducedCode_le {n : ℕ} (C : NeuralCode n) :
    codeBoolRank (reducedCode C) ≤ codeBoolRank C := by
  let M := Classical.choose (exists_representsCode C)
  have hM : RepresentsCode M C := Classical.choose_spec (exists_representsCode C)
  have hMred : RepresentsCode (M * reductionProjMatrix BoolSemifield C) (reducedCode C) :=
    representsCode_mul_reductionProjMatrix hM
  rw [codeBoolRank_eq_boolRank_of_representsCode hMred,
    codeBoolRank_eq_boolRank_of_representsCode hM]
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_spec M)
  refine boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr
    ⟨V, H * reductionProjMatrix BoolSemifield C, ?_⟩)
  calc
    M * reductionProjMatrix BoolSemifield C
        = (V * H) * reductionProjMatrix BoolSemifield C :=
      congrArg (· * reductionProjMatrix BoolSemifield C) hprod
    _ = V * (H * reductionProjMatrix BoolSemifield C) :=
      Matrix.mul_assoc V H (reductionProjMatrix BoolSemifield C)

/-! ### Lemma 6.3 (`lem:redundancylemma`, Redundancy Lemma) -/

theorem isRedundantTo_of_mem_trunkGens_subset {n : ℕ} {C : NeuralCode n} {i : Fin n}
    {σ τ : Finset (Fin n)} (hred : IsRedundantTo C i σ)
    (hτ : τ ∈ trunkGens C (trunk C σ)) (hsub : τ ⊆ σ) : IsRedundantTo C i τ := by
  obtain ⟨hiσ, heq⟩ := isRedundantTo_iff.mp hred
  have hne : (trunk C σ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, trunkGens_empty] at hτ
    exact Finset.notMem_empty _ hτ
  have htr : trunk C σ = trunk C τ := (mem_trunkGens_iff hne).mp hτ
  exact isRedundantTo_iff.mpr ⟨fun hiτ ↦ hiσ (hsub hiτ), heq.trans htr⟩

theorem isRedundantNeuron_iff_simpleTrunk_eq_trunk_neuronRoot_erase {n : ℕ}
    (C : NeuralCode n) (i : Fin n) :
    IsRedundantNeuron C i ↔ simpleTrunk C i = trunk C ((neuronRoot C i).erase i) := by
  refine ⟨fun hred ↦ ?_, fun heq ↦
    isRedundantNeuron_iff.mpr ⟨(neuronRoot C i).erase i,
      isRedundantTo_iff.mpr ⟨Finset.notMem_erase i _, heq⟩⟩⟩
  obtain ⟨σ, hσ⟩ := isRedundantNeuron_iff.mp hred
  obtain ⟨hiσ, heq⟩ := isRedundantTo_iff.mp hσ
  by_cases hne : (simpleTrunk C i).Nonempty
  · have hσmem : σ ∈ trunkGens C (simpleTrunk C i) := (mem_trunkGens_iff hne).mpr heq
    have hsub_root : σ ⊆ neuronRoot C i := by
      rw [neuronRoot_def]
      exact subset_codeRoot_of_mem_trunkGens hσmem
    have hsub_erase : σ ⊆ (neuronRoot C i).erase i :=
      Finset.subset_erase.mpr ⟨hsub_root, hiσ⟩
    have hroot_eq : simpleTrunk C i = trunk C (neuronRoot C i) := by
      rw [neuronRoot_def]
      exact trunk_codeRoot_eq_of_nonempty (IsTrunk.simpleTrunk C i) hne
    exact Finset.Subset.antisymm
      (hroot_eq ▸ trunk_antitone C (Finset.erase_subset i _))
      (heq ▸ trunk_antitone C hsub_erase)
  · have hemp : simpleTrunk C i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hroot : neuronRoot C i = Finset.univ := by
      rw [neuronRoot_def, hemp, codeRoot_empty]
    have hsub_erase : σ ⊆ (neuronRoot C i).erase i := by
      rw [hroot]
      exact Finset.subset_erase.mpr ⟨Finset.subset_univ σ, hiσ⟩
    have htr_sub : trunk C ((neuronRoot C i).erase i) ⊆ ∅ :=
      hemp ▸ heq ▸ trunk_antitone C hsub_erase
    exact hemp.trans (Finset.subset_empty.mp htr_sub).symm

/-! ### Lemma 6.4 (`lem:redundancybound`) -/

private theorem isTrivial_or_isRedundant_of_not_mem_range_reduceEmb {n : ℕ}
    (C : NeuralCode n) {j : Fin n} (hj : j ∉ Set.range (reduceEmb C)) :
    IsTrivialNeuron C j ∨ IsRedundantNeuron C j := by
  let e := reductionIso C
  let T' := e.invMorphism.preimage (simpleTrunk C j)
  have hT'_trunk : IsTrunk (reducedCode C) T' :=
    e.invMorphism.preimage_simpleTrunk_isTrunk j
  by_cases hne : T'.Nonempty
  · right
    obtain ⟨σ', hσ'⟩ := hT'_trunk.exists_eq_trunk_of_nonempty hne
    let σ := σ'.image (reduceEmb C)
    have hjσ : j ∉ σ := fun hmem ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      exact hj ⟨a, ha⟩
    refine isRedundantNeuron_iff.mpr ⟨σ, isRedundantTo_iff.mpr ⟨hjσ, ?_⟩⟩
    ext c
    rw [mem_simpleTrunk_iff, mem_trunk_iff]
    constructor
    · rintro ⟨hc, hjc⟩
      refine ⟨hc, ?_⟩
      have hcT' : (e ⟨c, hc⟩).1 ∈ T' := by
        rw [CodeMorphism.coe_mem_preimage_iff]
        have hinv : e.invMorphism (e ⟨c, hc⟩) = ⟨c, hc⟩ := e.left_inv ⟨c, hc⟩
        change (e.invMorphism (e ⟨c, hc⟩)).1 ∈ simpleTrunk C j
        rw [hinv]
        exact mem_simpleTrunk_iff.mpr ⟨hc, hjc⟩
      rw [hσ', mem_trunk_iff] at hcT'
      refine Finset.image_subset_iff.mpr fun a ha ↦ ?_
      have hae := hcT'.2 ha
      rw [reductionIso_apply, Finset.mem_filter] at hae
      exact hae.2
    · rintro ⟨hc, hsub⟩
      refine ⟨hc, ?_⟩
      have hsub' : σ' ⊆ (e ⟨c, hc⟩).1 := fun a ha ↦ by
        rw [reductionIso_apply, Finset.mem_filter]
        exact ⟨Finset.mem_univ a, hsub (Finset.mem_image_of_mem _ ha)⟩
      have hcT' : (e ⟨c, hc⟩).1 ∈ T' := by
        rw [hσ', mem_trunk_iff]
        exact ⟨(e ⟨c, hc⟩).2, hsub'⟩
      rw [CodeMorphism.coe_mem_preimage_iff] at hcT'
      have hinv : e.invMorphism (e ⟨c, hc⟩) = ⟨c, hc⟩ := e.left_inv ⟨c, hc⟩
      have hmem : (e.invMorphism (e ⟨c, hc⟩)).1 ∈ simpleTrunk C j := hcT'
      rw [hinv, mem_simpleTrunk_iff] at hmem
      exact hmem.2
  · left
    rw [isTrivialNeuron_iff]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    ext c
    simp only [mem_simpleTrunk_iff, Finset.notMem_empty, iff_false, not_and]
    intro hc hjc
    have hcT' : (e ⟨c, hc⟩).1 ∈ T' := by
      rw [CodeMorphism.coe_mem_preimage_iff]
      have hinv : e.invMorphism (e ⟨c, hc⟩) = ⟨c, hc⟩ := e.left_inv ⟨c, hc⟩
      change (e.invMorphism (e ⟨c, hc⟩)).1 ∈ simpleTrunk C j
      rw [hinv]
      exact mem_simpleTrunk_iff.mpr ⟨hc, hjc⟩
    rw [hne] at hcT'
    exact Finset.notMem_empty _ hcT'

/-- Scoped decidability for neuron redundancy over finite subsets of `Fin n`. -/
scoped instance instDecidablePredIsRedundantNeuron {n : ℕ} (C : NeuralCode n) :
    DecidablePred (IsRedundantNeuron C) := fun i ↦
  decidable_of_iff (∃ σ : Finset (Fin n), i ∉ σ ∧ simpleTrunk C i = trunk C σ)
    ⟨fun ⟨σ, h⟩ ↦ isRedundantNeuron_iff.mpr ⟨σ, isRedundantTo_iff.mpr h⟩,
     fun h ↦ let ⟨σ, hσ⟩ := isRedundantNeuron_iff.mp h; ⟨σ, isRedundantTo_iff.mp hσ⟩⟩

theorem codeBoolRank_le_reduced_add_redundant {n : ℕ} (C : NeuralCode n) :
    codeBoolRank C ≤
      codeBoolRank (reducedCode C) + (Finset.univ.filter (IsRedundantNeuron C)).card := by
  classical
  let M := Classical.choose (exists_representsCode C)
  have hM : RepresentsCode M C := Classical.choose_spec (exists_representsCode C)
  let P := reductionProjMatrix BoolSemifield C
  have hMred : RepresentsCode (M * P) (reducedCode C) :=
    representsCode_mul_reductionProjMatrix hM
  let r := codeBoolRank (reducedCode C)
  have hr : r = boolRank (M * P) := codeBoolRank_eq_boolRank_of_representsCode hMred
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (hr ▸ boolRank_spec (M * P))
  let R : Finset (Fin n) :=
    Finset.univ.filter (fun j ↦ j ∉ Set.range (reduceEmb C) ∧ ¬ IsTrivialNeuron C j)
  have hR_sub : R ⊆ Finset.univ.filter (IsRedundantNeuron C) := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ j,
      (isTrivial_or_isRedundant_of_not_mem_range_reduceEmb C hj.2.1).resolve_left hj.2.2⟩
  let k := R.card
  let eR : Fin k ≃ R := R.equivFin.symm
  let H₀ : Matrix (Fin r) (Fin n) BoolSemifield :=
    fun a col ↦ ∑ b : Fin (reduceDim C), if col = reduceEmb C b then H a b else 0
  let V' : Matrix (Fin C.card) (Fin (r + k)) BoolSemifield :=
    fun row ↦ Fin.addCases (fun a ↦ V row a) (fun b ↦ M row (eR b).1)
  let H' : Matrix (Fin (r + k)) (Fin n) BoolSemifield :=
    Fin.addCases (fun a col ↦ H₀ a col) (fun b col ↦ if col = (eR b).1 then 1 else 0)
  have hP_emb : ∀ (a : Fin r) (b₀ : Fin (reduceDim C)), H₀ a (reduceEmb C b₀) = H a b₀ := by
    intro a b₀
    dsimp only [H₀]
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hne
      have hne' : reduceEmb C b₀ ≠ reduceEmb C b :=
        fun h ↦ hne ((reduceEmb C).injective h).symm
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hP_not_mem : ∀ (a : Fin r) {col : Fin n},
      col ∉ Set.range (reduceEmb C) → H₀ a col = 0 := by
    intro a col hcol
    dsimp only [H₀]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : col ≠ reduceEmb C b := fun h ↦ hcol ⟨b, h.symm⟩
    simp [hne]
  have hfac : M = V' * H' := by
    refine Matrix.ext fun row col ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    have hleft : (∑ a : Fin r, V' row (Fin.castAdd k a) * H' (Fin.castAdd k a) col) =
        ∑ a : Fin r, V row a * H₀ a col := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [V', H']
    have hright : (∑ b : Fin k, V' row (Fin.natAdd r b) * H' (Fin.natAdd r b) col) =
        ∑ b : Fin k, if col = (eR b).1 then M row (eR b).1 else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [V', H']
      rw [Fin.addCases_right, Fin.addCases_right]
      by_cases hcb : col = (eR b).1 <;> simp [hcb]
    rw [hleft, hright]
    by_cases hmem : col ∈ Set.range (reduceEmb C)
    · obtain ⟨b₀, rfl⟩ := hmem
      have hsum1 : (∑ a : Fin r, V row a * H₀ a (reduceEmb C b₀)) = M row (reduceEmb C b₀) := by
        calc
          (∑ a : Fin r, V row a * H₀ a (reduceEmb C b₀))
              = ∑ a : Fin r, V row a * H a b₀ :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hP_emb a b₀]
          _ = (V * H) row b₀ := by rw [Matrix.mul_apply]
          _ = (M * P) row b₀ := by rw [← hprod]
          _ = M row (reduceEmb C b₀) := mul_reductionProjMatrix_apply BoolSemifield M C row b₀
      have hsum2 : (∑ b : Fin k, if reduceEmb C b₀ = (eR b).1 then M row (eR b).1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hbR := (Finset.mem_filter.mp (eR b).2).2.1
        have hne : reduceEmb C b₀ ≠ (eR b).1 := fun h ↦ hbR ⟨b₀, h⟩
        simp [hne]
      rw [hsum1, hsum2, add_zero]
    · have hsum1 : (∑ a : Fin r, V row a * H₀ a col) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hP_not_mem a hmem, mul_zero]
      rw [hsum1, zero_add]
      by_cases htriv : IsTrivialNeuron C col
      · rw [(isTrivialNeuron_iff_matrix_col_zero hM col).mp htriv row]
        symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hnt := (Finset.mem_filter.mp (eR b).2).2.2
        have hne : col ≠ (eR b).1 := fun h ↦ hnt (h ▸ htriv)
        simp [hne]
      · have hcolR : col ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ col, hmem, htriv⟩
        let b₀ : Fin k := eR.symm ⟨col, hcolR⟩
        have hb₀ : (eR b₀).1 = col := congrArg Subtype.val (eR.apply_symm_apply ⟨col, hcolR⟩)
        rw [Finset.sum_eq_single b₀]
        · simp [hb₀]
        · intro b _ hne
          have hne' : col ≠ (eR b).1 :=
            fun h ↦ hne (eR.injective (Subtype.ext (hb₀.trans h)).symm)
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [codeBoolRank_eq_boolRank_of_representsCode hM]
  exact (boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr ⟨V', H', hfac⟩)).trans
    (Nat.add_le_add_left (Finset.card_le_card hR_sub) r)

/-! ### Monomial rank and Theorem 6.6 (`thm:monomialrankbound`) -/

/-- A neural ring `NeuralRing C` is generated by `r` monomials if there exists a surjective
`ZMod 2`-algebra homomorphism `MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] NeuralRing C` sending
every variable to the image of a monomial `x^τ`. -/
def IsGeneratedByMonomials {n : ℕ} (C : NeuralCode n) (r : ℕ) : Prop :=
  ∃ φ : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] NeuralRing C,
    Function.Surjective φ ∧
      ∀ j : Fin r, ∃ τ : Finset (Fin n), φ (MvPolynomial.X j) = neuralRingMk C (monomialOfSet τ)

theorem isGeneratedByMonomials_iff {n : ℕ} {C : NeuralCode n} {r : ℕ} :
    IsGeneratedByMonomials C r ↔
      ∃ φ : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] NeuralRing C,
        Function.Surjective φ ∧
          ∀ j : Fin r,
            ∃ τ : Finset (Fin n), φ (MvPolynomial.X j) = neuralRingMk C (monomialOfSet τ) := by
  rw [IsGeneratedByMonomials]

theorem exists_isGeneratedByMonomials_dim {n : ℕ} (C : NeuralCode n) :
    IsGeneratedByMonomials C n := by
  refine isGeneratedByMonomials_iff.mpr
    ⟨Ideal.Quotient.mkₐ (ZMod 2) (vanishingIdeal C),
      Ideal.Quotient.mkₐ_surjective (ZMod 2) (vanishingIdeal C), fun j ↦ ⟨{j}, ?_⟩⟩
  rw [Ideal.Quotient.mkₐ_eq_mk, monomialOfSet_def, Finset.prod_singleton, neuralRingMk_def]

theorem isGeneratedByMonomials_mono {n : ℕ} {C : NeuralCode n} {k r : ℕ} (hkr : k ≤ r)
    (hk : IsGeneratedByMonomials C k) : IsGeneratedByMonomials C r := by
  obtain ⟨φ, hsurj, hmon⟩ := isGeneratedByMonomials_iff.mp hk
  let ψ : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] NeuralRing C :=
    MvPolynomial.aeval fun j ↦ if hj : j.1 < k then φ (MvPolynomial.X ⟨j.1, hj⟩) else 1
  refine isGeneratedByMonomials_iff.mpr ⟨ψ, fun y ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hsurj y
    refine ⟨MvPolynomial.rename (Fin.castLE hkr) p, ?_⟩
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.rename_X, hp]
      congr 1
      simp [ψ, i.isLt]
  · by_cases hjk : j.1 < k
    · obtain ⟨τ, hτ⟩ := hmon ⟨j.1, hjk⟩
      refine ⟨τ, ?_⟩
      simpa [ψ, hjk] using hτ
    · refine ⟨∅, ?_⟩
      simp [ψ, hjk, monomialOfSet_def, neuralRingMk_def]

/-- The monomial rank of a combinatorial neural code `C`, defined as the smallest `r` for which
`NeuralRing C` is generated by `r` monomials. -/
noncomputable def monomialRank {n : ℕ} (C : NeuralCode n) : ℕ :=
  @Nat.find (IsGeneratedByMonomials C) (Classical.decPred _)
    ⟨n, exists_isGeneratedByMonomials_dim C⟩

theorem monomialRank_def {n : ℕ} (C : NeuralCode n) :
    monomialRank C = @Nat.find (IsGeneratedByMonomials C) (Classical.decPred _)
      ⟨n, exists_isGeneratedByMonomials_dim C⟩ := by
  rw [monomialRank]

theorem monomialRank_spec {n : ℕ} (C : NeuralCode n) :
    IsGeneratedByMonomials C (monomialRank C) := by
  rw [monomialRank_def]
  exact @Nat.find_spec (IsGeneratedByMonomials C) (Classical.decPred _)
    ⟨n, exists_isGeneratedByMonomials_dim C⟩

theorem monomialRank_le_iff {n : ℕ} {C : NeuralCode n} {r : ℕ} :
    monomialRank C ≤ r ↔ IsGeneratedByMonomials C r := by
  refine ⟨fun h ↦ isGeneratedByMonomials_mono h (monomialRank_spec C), fun h ↦ ?_⟩
  rw [monomialRank_def]
  exact @Nat.find_min' (IsGeneratedByMonomials C) (Classical.decPred _)
    ⟨n, exists_isGeneratedByMonomials_dim C⟩ r h

theorem monomialRank_le_dim {n : ℕ} (C : NeuralCode n) : monomialRank C ≤ n :=
  monomialRank_le_iff.mpr (exists_isGeneratedByMonomials_dim C)

private theorem exists_col_eq_one_of_eq_boolRank {m r n : ℕ}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} {V : Matrix (Fin m) (Fin r) BoolSemifield}
    {H : Matrix (Fin r) (Fin n) BoolSemifield} (hr : r = boolRank M) (hprod : M = V * H)
    (j : Fin r) : ∃ row : Fin m, V row j = 1 := by
  rcases r with _ | r'
  · exact Fin.elim0 j
  · by_contra hnone
    push Not at hnone
    have hzero : ∀ row : Fin m, V row j = 0 := fun row ↦
      (BoolSemifield.eq_zero_or_eq_one (V row j)).resolve_right (hnone row)
    let V'' : Matrix (Fin m) (Fin r') BoolSemifield := fun row a ↦ V row (j.succAbove a)
    let H'' : Matrix (Fin r') (Fin n) BoolSemifield := fun a col ↦ H (j.succAbove a) col
    have hfac : M = V'' * H'' := by
      ext row col
      rw [hprod, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succAbove _ j,
        hzero row, zero_mul, zero_add]
    have hle : boolRank M ≤ r' :=
      boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr ⟨V'', H'', hfac⟩)
    omega

theorem monomialRank_le_codeBoolRank {n : ℕ} (C : NeuralCode n) :
    monomialRank C ≤ codeBoolRank C := by
  let M := Classical.choose (exists_representsCode C)
  have hM : RepresentsCode M C := Classical.choose_spec (exists_representsCode C)
  let r := codeBoolRank C
  have hr : r = boolRank M := codeBoolRank_eq_boolRank_of_representsCode hM
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (hr ▸ boolRank_spec M)
  let V' := boolMatrixResidual M H
  have hprod' : M = V' * H := (exists_boolMatrix_mul_eq_iff_residual M H).mp ⟨V, hprod⟩
  have hmax' : IsHMaximal V' H := by rw [isHMaximal_iff, ← hprod']
  obtain ⟨f, _, hbij, hfrow⟩ := isBMF_of_isHMaximal_factorization hM hprod' hmax'
  have hcol : ∀ j : Fin r, ∃ row : Fin C.card, V' row j = 1 :=
    exists_col_eq_one_of_eq_boolRank hr hprod'
  have hne : ∀ j : Fin r, (f.preimage (simpleTrunk (matrixCode V') j)).Nonempty := fun j ↦ by
    obtain ⟨row, hVj⟩ := hcol j
    let c : C := ⟨boolVecSupport (M row), (mem_code_iff_exists_row hM).mpr ⟨row, rfl⟩⟩
    refine ⟨c.1, CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(f c).2, ?_⟩)⟩
    rw [hfrow row, mem_boolVecSupport_iff]
    exact hVj
  let q : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] NeuralRing (matrixCode V') :=
    Ideal.Quotient.mkₐ (ZMod 2) (vanishingIdeal (matrixCode V'))
  let φ : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] NeuralRing C :=
    (pullbackAlgHom f).comp q
  have hpb_surj : Function.Surjective (pullbackAlgHom f) := fun y ↦ by
    let e := Equiv.ofBijective f hbij
    let g : matrixCode V' → ZMod 2 := fun d ↦ neuralRingAlgEquiv C y (e.symm d)
    refine ⟨(neuralRingAlgEquiv (matrixCode V')).symm g, ?_⟩
    apply (neuralRingAlgEquiv C).injective
    ext c
    rw [neuralRingAlgEquiv_pullbackAlgHom, AlgEquiv.apply_symm_apply]
    exact congrArg (neuralRingAlgEquiv C y) (e.symm_apply_apply c)
  have hφ_surj : Function.Surjective φ :=
    hpb_surj.comp (Ideal.Quotient.mkₐ_surjective (ZMod 2) (vanishingIdeal (matrixCode V')))
  refine monomialRank_le_iff.mpr (isGeneratedByMonomials_iff.mpr ⟨φ, hφ_surj, fun j ↦ ?_⟩)
  refine ⟨canonicalRep f j, ?_⟩
  have hqX : q (MvPolynomial.X j) = coordFunc (matrixCode V') j := by
    rw [coordFunc_def, neuralRingMk_def]
    exact congrArg (fun g ↦ g (MvPolynomial.X j))
      (Ideal.Quotient.mkₐ_eq_mk (ZMod 2) (vanishingIdeal (matrixCode V')))
  rw [AlgHom.comp_apply, hqX, canonicalRep_def]
  exact pullbackAlgHom_coordFunc_of_isRepresentative (canonicalRep_isRepresentative f hne) j

end Papers.arxiv_2603_10837
