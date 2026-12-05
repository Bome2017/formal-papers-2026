module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Hung Le, "Breaking ACDGV MinRank
   Gabidulin encryption schemes over matrix codes", arXiv:2608.03328 (v2),
   https://arxiv.org/abs/2608.03328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03328.Preliminaries
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Hybrid Distinguisher: Phases 1–2 (Compression, Valid Guesses, and Bilinear System)

Formalizes Section 3 through the bilinear-to-linearized matrix reduction of Section 3.1 Phase 2
(`article_asiacrypt.tex:382-589`) of *Breaking ACDGV MinRank Gabidulin encryption schemes over
matrix codes* (`arXiv:2608.03328v2`):

* Compression map `δ_{U,V}(X) = U X V` (`compressedCode`), the quotient equivalence relation
  `(U', V') ~ (U, V)` under `GL_m(F) × GL_{k+1}(F)` (`CompressionPairRel`), and invariance of
  matrix-code equivalence under this relation (`article_asiacrypt.tex:388-406`).
* Guess-`V`-solve-`U` Phase 1 (`article_asiacrypt.tex:409-418`): valid column compressions
  `IsValidColComp`, explicit construction of valid pairs from `EGMCSecret`, the Grassmannian
  subspace sufficiency bridge `isValidColComp_of_range_le_targetColSpace`, exact Grassmannian
  validity probability `qBinom q n (k+1) / qBinom q (n+ℓ₂) (k+1)`, and upper bound `≤ q^{-(k+1)ℓ₂}`.
* Guess-`V`-solve-`U` Phase 2 (`article_asiacrypt.tex:420-589`): coordinate-wise column expansion
  `colExpand`, repaired right-equivalent and quotient-representative forms of Proposition
  `prop:main_prop` (`article_asiacrypt.tex:441-464`), the bilinear-to-linearized matrix
  `systemMatrix A(V)`, and equivalence between the hyperplane constraint `⟨h, col_γ(U cᵢ V)⟩ = 0`
  (`eq:main`, `eq:hyperplaneconstraint`) and `A(V) *ᵥ vec(h uᵀ) = 0` (`eq:linearized-Fqm`).
-/

open scoped Matrix Finset

public section

namespace Papers.arxiv_2608_03328

section CompressionAndEquivalence

variable {F : Type*} [Field F]

/-- Compressed matrix code `S_{U,V} = δ_{U,V}(C) = U * C * V` (`article_asiacrypt.tex:388-396`). -/
noncomputable def compressedCode {m₀ m₁ n₀ n₁ : ℕ}
    (C : Submodule F (Matrix (Fin m₀) (Fin n₀) F))
    (U : Matrix (Fin m₁) (Fin m₀) F) (V : Matrix (Fin n₀) (Fin n₁) F) :
    Submodule F (Matrix (Fin m₁) (Fin n₁) F) :=
  C.map (compressMap U V)

theorem compressedCode_def {m₀ m₁ n₀ n₁ : ℕ}
    (C : Submodule F (Matrix (Fin m₀) (Fin n₀) F))
    (U : Matrix (Fin m₁) (Fin m₀) F) (V : Matrix (Fin n₀) (Fin n₁) F) :
    compressedCode C U V = C.map (compressMap U V) := by rfl

@[simp]
theorem mem_compressedCode_iff {m₀ m₁ n₀ n₁ : ℕ}
    {C : Submodule F (Matrix (Fin m₀) (Fin n₀) F)}
    {U : Matrix (Fin m₁) (Fin m₀) F} {V : Matrix (Fin n₀) (Fin n₁) F}
    {Y : Matrix (Fin m₁) (Fin n₁) F} :
    Y ∈ compressedCode C U V ↔ ∃ X ∈ C, U * X * V = Y := by
  simp only [compressedCode_def, Submodule.mem_map, compressMap_apply]

/-- Quotient relation `(U', V') ~ (U, V)` iff `(U', V') = (G * U, V * H)` for some
`G ∈ GL_m(F)` and `H ∈ GL_{k+1}(F)` (`article_asiacrypt.tex:402-406`). -/
def CompressionPairRel {m n k ℓ₁ ℓ₂ : ℕ}
    (p' p : Matrix (Fin m) (Fin (m + ℓ₁)) F × Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : Prop :=
  ∃ (G : GL (Fin m) F) (H : GL (Fin (k + 1)) F), p'.1 = G.val * p.1 ∧ p'.2 = p.2 * H.val

theorem compressionPairRel_def {m n k ℓ₁ ℓ₂ : ℕ}
    (p' p : Matrix (Fin m) (Fin (m + ℓ₁)) F × Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    CompressionPairRel p' p ↔
      ∃ (G : GL (Fin m) F) (H : GL (Fin (k + 1)) F),
        p'.1 = G.val * p.1 ∧ p'.2 = p.2 * H.val := Iff.rfl

variable (F) in
theorem equivalence_compressionPairRel (m n k ℓ₁ ℓ₂ : ℕ) :
    Equivalence (CompressionPairRel (F := F) (m := m) (n := n) (k := k) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂))
    where
  refl p := ⟨1, 1, by simp, by simp⟩
  symm := by
    rintro ⟨U', V'⟩ ⟨U, V⟩ ⟨G, H, rfl, rfl⟩
    refine ⟨G⁻¹, H⁻¹, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    · rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  trans := by
    rintro ⟨U₂, V₂⟩ ⟨U₁, V₁⟩ ⟨U₀, V₀⟩ ⟨G₂, H₂, rfl, rfl⟩ ⟨G₁, H₁, rfl, rfl⟩
    refine ⟨G₂ * G₁, H₁ * H₂, ?_, ?_⟩
    · simp only [Units.val_mul, Matrix.mul_assoc]
    · simp only [Units.val_mul, Matrix.mul_assoc]

/-- `S_{G U, V H} = G * S_{U,V} * H` (`article_asiacrypt.tex:403-406`). -/
theorem compressedCode_eq_mulLeftRight_of_pair {m n k ℓ₁ ℓ₂ : ℕ}
    (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F))
    {U U' : Matrix (Fin m) (Fin (m + ℓ₁)) F}
    {V V' : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F}
    (G : GL (Fin m) F) (H : GL (Fin (k + 1)) F)
    (hU : U' = G.val * U) (hV : V' = V * H.val) :
    compressedCode C U' V' = (compressedCode C U V).map (mulLeftRightMap G.val H.val) := by
  subst hU hV
  ext Y
  simp only [mem_compressedCode_iff, Submodule.mem_map, mulLeftRightMap_apply]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨U * X * V, ⟨X, hX, rfl⟩, ?_⟩
    simp only [Matrix.mul_assoc]
  · rintro ⟨Z, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨X, hX, ?_⟩
    simp only [Matrix.mul_assoc]

/-- Equivalence to a target matrix code depends only on the `CompressionPairRel` class
(`article_asiacrypt.tex:402-406`). -/
theorem isMatrixCodeEquiv_compressedCode_iff_of_rel {m n k ℓ₁ ℓ₂ : ℕ}
    (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F))
    {U U' : Matrix (Fin m) (Fin (m + ℓ₁)) F}
    {V V' : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F}
    (hrel : CompressionPairRel (U', V') (U, V))
    (T : Submodule F (Matrix (Fin m) (Fin (k + 1)) F)) :
    IsMatrixCodeEquiv (compressedCode C U' V') T ↔
      IsMatrixCodeEquiv (compressedCode C U V) T := by
  rcases hrel with ⟨G, H, hU, hV⟩
  have hcode : compressedCode C U' V' =
      (compressedCode C U V).map (mulLeftRightMap G.val H.val) :=
    compressedCode_eq_mulLeftRight_of_pair C G H hU hV
  have heq : IsMatrixCodeEquiv (compressedCode C U V) (compressedCode C U' V') := by
    rw [isMatrixCodeEquiv_def]
    exact ⟨G, H, hcode⟩
  exact ⟨fun h ↦ isMatrixCodeEquiv_trans heq h,
    fun h ↦ isMatrixCodeEquiv_trans (isMatrixCodeEquiv_symm heq) h⟩

end CompressionAndEquivalence

section Phase1ValidGuesses

/-- Valid column compression `V ∈ F^{(n+ℓ₂)×(k+1)}` in the guess-`V`-solve-`U` direction
(`article_asiacrypt.tex:410`): full rank `k + 1`, with a full-rank `U` such that `S_{U,V}` is
equivalent to a `[k+1, k]` Gabidulin matrix code over `E`. -/
def IsValidColComp (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F))
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : Prop :=
  V.rank = k + 1 ∧
    ∃ (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) (γ : Module.Basis (Fin m) F E)
      (g : Fin (k + 1) → E),
      U.rank = m ∧ LinearIndependent F g ∧
        IsMatrixCodeEquiv (compressedCode C U V) (RankMetric.matrixGabidulinCode γ g k)

theorem isValidColComp_def (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F))
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    IsValidColComp F E k m n ℓ₁ ℓ₂ C V ↔
      V.rank = k + 1 ∧
        ∃ (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) (γ : Module.Basis (Fin m) F E)
          (g : Fin (k + 1) → E),
          U.rank = m ∧ LinearIndependent F g ∧
            IsMatrixCodeEquiv (compressedCode C U V) (RankMetric.matrixGabidulinCode γ g k) :=
  Iff.rfl

/-- Compressed evaluation vector `g'_j = ∑ s, (V''_{s,j}) • g_s` for `V'' : F^{n × r}`. -/
noncomputable def compressedEvalTuple {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n r : ℕ} (g : Fin n → E) (V'' : Matrix (Fin n) (Fin r) F) : Fin r → E :=
  fun j ↦ ∑ s : Fin n, algebraMap F E (V'' s j) * g s

theorem compressedEvalTuple_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n r : ℕ} (g : Fin n → E) (V'' : Matrix (Fin n) (Fin r) F) (j : Fin r) :
    compressedEvalTuple g V'' j = ∑ s : Fin n, algebraMap F E (V'' s j) * g s := (rfl)

theorem linearIndependent_compressedEvalTuple {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n r : ℕ} {g : Fin n → E} (hg : LinearIndependent F g)
    {V'' : Matrix (Fin n) (Fin r) F} (hV : V''.rank = r) :
    LinearIndependent F (compressedEvalTuple g V'') := by
  have hinj : Function.Injective V''.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker V''.mulVecLin
    change V''.rank + Module.finrank F (LinearMap.ker V''.mulVecLin) =
      Module.finrank F (Fin r → F) at hrk
    rw [Module.finrank_pi, Fintype.card_fin, hV] at hrk
    omega
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∑ s : Fin n, (V'' *ᵥ c) s • g s = 0 := by
    calc ∑ s : Fin n, (V'' *ᵥ c) s • g s
        = ∑ s : Fin n, ∑ j : Fin r, (V'' s j * c j) • g s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
      _ = ∑ j : Fin r, c j • (∑ s : Fin n, algebraMap F E (V'' s j) * g s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm (V'' s j)]
      _ = 0 := hc
  have hv0 : V'' *ᵥ c = 0 := by
    ext s
    exact Fintype.linearIndependent_iff.mp hg (V'' *ᵥ c) hsum s
  have hc0 : c = 0 := hinj (hv0.trans (map_zero V''.mulVecLin).symm)
  intro j
  exact congrFun hc0 j

private lemma basisCoordMatrix_mul_right {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n r : ℕ} (γ : Module.Basis (Fin m) F E) (x : Fin n → E) (V'' : Matrix (Fin n) (Fin r) F) :
    RankMetric.basisCoordMatrix γ x * V'' =
      RankMetric.basisCoordMatrix γ (compressedEvalTuple x V'') := by
  ext i j
  rw [Matrix.mul_apply, RankMetric.basisCoordMatrix_apply, compressedEvalTuple_def, map_sum]
  have heval : ∀ t : Finset (Fin n),
      (∑ s ∈ t, γ.repr (algebraMap F E (V'' s j) * x s)) i =
        ∑ s ∈ t, γ.repr (algebraMap F E (V'' s j) * x s) i := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha]
  rw [heval]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [RankMetric.basisCoordMatrix_apply, ← Algebra.smul_def, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma qPolyEval_compressedEvalTuple {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n r k : ℕ} (f : Fin k → E) (g : Fin n → E) (V'' : Matrix (Fin n) (Fin r) F) :
    (fun j ↦ RankMetric.qPolyEval F f (compressedEvalTuple g V'' j)) =
      compressedEvalTuple (fun s ↦ RankMetric.qPolyEval F f (g s)) V'' := by
  ext j
  rw [compressedEvalTuple_def, compressedEvalTuple_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

private lemma rank_mul_gl_left {F : Type*} [Field F] {a b : ℕ}
    (G : GL (Fin a) F) (M : Matrix (Fin a) (Fin b) F) :
    (G.val * M).rank = M.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right G.val M) ?_
  calc M.rank = (G⁻¹.val * (G.val * M)).rank := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ ≤ (G.val * M).rank := Matrix.rank_mul_le_right _ _

private lemma rank_mul_gl_right {F : Type*} [Field F] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) F) (G : GL (Fin b) F) :
    (M * G.val).rank = M.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left M G.val) ?_
  calc M.rank = ((M * G.val) * G⁻¹.val).rank := by
        rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    _ ≤ (M * G.val).rank := Matrix.rank_mul_le_left _ _

/-- For any `EGMCSecret` and `V'' ∈ F^{n × (k+1)}`, choosing `U = [I_m | 0] P⁻¹` and
`V = Q⁻¹ [V''; 0]` yields `S_{U,V} = Ψ_γ(G_{g'}(k+1, k, m))` where `g' = compressedEvalTuple g V''`
(`article_asiacrypt.tex:412-414`). -/
theorem compressedCode_egmc_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂)
    (V'' : Matrix (Fin n) (Fin (k + 1)) F) :
    compressedCode sk.code (rowTrunc m ℓ₁ F * sk.P⁻¹.val) (sk.Q⁻¹.val * colExtend n ℓ₂ V'') =
      RankMetric.matrixGabidulinCode sk.γ (compressedEvalTuple sk.g V'') k := by
  have hm : Module.finrank F E = m := by
    rw [Module.finrank_eq_card_basis sk.γ, Fintype.card_fin]
  have hcomp_elem : ∀ (A : Matrix (Fin m) (Fin n) F) (R : Matrix (Fin m) (Fin ℓ₂) F)
      (R' : Matrix (Fin ℓ₁) (Fin n) F) (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F),
      (rowTrunc m ℓ₁ F * sk.P⁻¹.val) *
        (sk.P.val * blockEmbed A R R' R'' * sk.Q.val) *
        (sk.Q⁻¹.val * colExtend n ℓ₂ V'') = A * V'' := by
    intro A R R' R''
    have hP : (rowTrunc m ℓ₁ F * sk.P⁻¹.val) * (sk.P.val * blockEmbed A R R' R'') =
        rowTrunc m ℓ₁ F * blockEmbed A R R' R'' := by
      calc (rowTrunc m ℓ₁ F * sk.P⁻¹.val) * (sk.P.val * blockEmbed A R R' R'')
          = rowTrunc m ℓ₁ F * ((sk.P⁻¹.val * sk.P.val) * blockEmbed A R R' R'') := by
            simp only [Matrix.mul_assoc]
        _ = rowTrunc m ℓ₁ F * blockEmbed A R R' R'' := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    calc (rowTrunc m ℓ₁ F * sk.P⁻¹.val) *
          (sk.P.val * blockEmbed A R R' R'' * sk.Q.val) *
          (sk.Q⁻¹.val * colExtend n ℓ₂ V'')
        = ((rowTrunc m ℓ₁ F * sk.P⁻¹.val) * (sk.P.val * blockEmbed A R R' R'')) *
            (sk.Q.val * (sk.Q⁻¹.val * colExtend n ℓ₂ V'')) := by
          simp only [Matrix.mul_assoc]
      _ = (rowTrunc m ℓ₁ F * blockEmbed A R R' R'') *
            (sk.Q.val * (sk.Q⁻¹.val * colExtend n ℓ₂ V'')) := by
          rw [hP]
      _ = rowTrunc m ℓ₁ F * blockEmbed A R R' R'' *
            ((sk.Q.val * sk.Q⁻¹.val) * colExtend n ℓ₂ V'') := by
          simp only [Matrix.mul_assoc]
      _ = rowTrunc m ℓ₁ F * blockEmbed A R R' R'' * colExtend n ℓ₂ V'' := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      _ = A * V'' := rowTrunc_mul_blockEmbed_mul_colExtend A R R' R'' V''
  ext Y
  rw [mem_compressedCode_iff, RankMetric.mem_matrixGabidulinCode_iff]
  constructor
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨A, R, R', R'', hA, rfl⟩ := sk.mem_code_exists_block hM
    rw [hcomp_elem A R R' R'']
    rcases RankMetric.mem_matrixGabidulinCode_iff.mp hA with ⟨x, hx, rfl⟩
    rcases RankMetric.mem_gabidulinCode_iff.mp hx with ⟨f, hf⟩
    have hx' : x = fun s ↦ RankMetric.qPolyEval F f (sk.g s) := by
      ext s; exact (hf s).symm
    subst hx'
    refine ⟨compressedEvalTuple (fun s ↦ RankMetric.qPolyEval F f (sk.g s)) V'', ?_, ?_⟩
    · rw [← qPolyEval_compressedEvalTuple]
      exact RankMetric.mem_gabidulinCode_iff.mpr ⟨f, fun _ ↦ rfl⟩
    · exact (basisCoordMatrix_mul_right sk.γ _ V'').symm
  · rintro ⟨y, hy, rfl⟩
    rcases RankMetric.mem_gabidulinCode_iff.mp hy with ⟨f, hf⟩
    have hy' : y = compressedEvalTuple (fun s ↦ RankMetric.qPolyEval F f (sk.g s)) V'' := by
      ext j
      rw [← hf j]
      exact congrFun (qPolyEval_compressedEvalTuple f sk.g V'') j
    subst hy'
    let A := RankMetric.basisCoordMatrix sk.γ (fun s ↦ RankMetric.qPolyEval F f (sk.g s))
    have hA_mem : A ∈ RankMetric.matrixGabidulinCode sk.γ sk.g k :=
      RankMetric.mem_matrixGabidulinCode_iff.mpr
        ⟨_, RankMetric.mem_gabidulinCode_iff.mpr ⟨f, fun _ ↦ rfl⟩, rfl⟩
    rw [← sk.hB_span] at hA_mem
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hA_mem
    have hA_eq : A = ∑ i : Fin (k * m), c i • sk.B i := by
      rw [← hc]
      exact Finsupp.sum_fintype c (fun i a ↦ a • sk.B i) (fun _ ↦ zero_smul _ _)
    let M : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F :=
      ∑ i : Fin (k * m), c i • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i
    have hM_mem : M ∈ sk.code := by
      rw [EGMCSecret.code_def, rrcCode_def]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨M, hM_mem, ?_⟩
    have hM_decomp : ∃ R R' R'', M = sk.P.val * blockEmbed A R R' R'' * sk.Q.val := by
      refine ⟨∑ i, c i • sk.R i, ∑ i, c i • sk.R' i, ∑ i, c i • sk.R'' i, ?_⟩
      have hB_sum : blockEmbed A (∑ i, c i • sk.R i) (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) =
          ∑ i : Fin (k * m), c i • blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i) := by
        rw [hA_eq]
        ext r s
        rw [Matrix.sum_apply]
        refine Fin.addCases (m := m) (n := ℓ₁)
          (motive := fun r ↦
            blockEmbed (∑ i, c i • sk.B i) (∑ i, c i • sk.R i)
              (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) r s =
            ∑ i, (c i • blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i)) r s)
          (fun r₀ ↦ Fin.addCases (m := n) (n := ℓ₂)
            (motive := fun s ↦
              blockEmbed (∑ i, c i • sk.B i) (∑ i, c i • sk.R i)
                (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) (Fin.castAdd ℓ₁ r₀) s =
              ∑ i, (c i • blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i))
                (Fin.castAdd ℓ₁ r₀) s)
            (fun s₀ ↦ by simp [Matrix.sum_apply, smul_eq_mul])
            (fun s₁ ↦ by simp [Matrix.sum_apply, smul_eq_mul]) s)
          (fun r₁ ↦ Fin.addCases (m := n) (n := ℓ₂)
            (motive := fun s ↦
              blockEmbed (∑ i, c i • sk.B i) (∑ i, c i • sk.R i)
                (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) (Fin.natAdd m r₁) s =
              ∑ i, (c i • blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i))
                (Fin.natAdd m r₁) s)
            (fun s₀ ↦ by simp [Matrix.sum_apply, smul_eq_mul])
            (fun s₁ ↦ by simp [Matrix.sum_apply, smul_eq_mul]) s) r
      rw [hB_sum, Matrix.mul_sum, Matrix.sum_mul]
      dsimp only [M]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rrcTransform_apply, Matrix.mul_smul, Matrix.smul_mul]
    rcases hM_decomp with ⟨R, R', R'', hMeq⟩
    rw [hMeq, hcomp_elem A R R' R'']
    exact basisCoordMatrix_mul_right sk.γ _ V''

theorem isValidColComp_of_eq_inv_mul_colExtend {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂)
    {V'' : Matrix (Fin n) (Fin (k + 1)) F} (hV'' : V''.rank = k + 1) :
    IsValidColComp F E k m n ℓ₁ ℓ₂ sk.code (sk.Q⁻¹.val * colExtend n ℓ₂ V'') := by
  refine ⟨?_, rowTrunc m ℓ₁ F * sk.P⁻¹.val, sk.γ, compressedEvalTuple sk.g V'', ?_, ?_, ?_⟩
  · rw [rank_mul_gl_left, rank_colExtend_eq, hV'']
  · rw [rank_mul_gl_right, rank_rowTrunc]
  · exact linearIndependent_compressedEvalTuple sk.hg hV''
  · rw [compressedCode_egmc_eq]
    exact isMatrixCodeEquiv_refl _

/-- Sufficient Grassmannian subspace condition for column-compression validity
(`article_asiacrypt.tex:412-418`): any full-rank `V ∈ F^{(n+ℓ₂) × (k+1)}` whose column space
`LinearMap.range V.mulVecLin` lies in the `n`-dimensional target subspace
`W_Q = W₀.map sk.Q⁻¹.val.mulVecLin` is a valid column compression for `sk.code`. -/
theorem isValidColComp_of_range_le_targetColSpace {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂)
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} (hV : V.rank = k + 1)
    (hsub : LinearMap.range V.mulVecLin ≤
      (Submodule.span F
        (Set.range (fun i : Fin n ↦
          Pi.single (M := fun _ ↦ F) (Fin.castAdd ℓ₂ i) (1 : F)))).map
        sk.Q⁻¹.val.mulVecLin) :
    IsValidColComp F E k m n ℓ₁ ℓ₂ sk.code V := by
  let W₀ : Submodule F (Fin (n + ℓ₂) → F) :=
    Submodule.span F
      (Set.range (fun i : Fin n ↦ Pi.single (M := fun _ ↦ F) (Fin.castAdd ℓ₂ i) (1 : F)))
  have hW₀_zero : ∀ w ∈ W₀, ∀ i₁ : Fin ℓ₂, w (Fin.natAdd n i₁) = 0 := by
    intro w hw i₁
    refine Submodule.span_induction (p := fun x _ ↦ x (Fin.natAdd n i₁) = 0)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i₀, rfl⟩
      have hne : Fin.natAdd n i₁ ≠ Fin.castAdd ℓ₂ i₀ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      exact Pi.single_eq_of_ne (M := fun _ ↦ F) hne (1 : F)
    · rfl
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ hx
      simp [hx]
  let V'' : Matrix (Fin n) (Fin (k + 1)) F :=
    Matrix.submatrix (sk.Q.val * V) (Fin.castAdd ℓ₂) id
  have hQV : sk.Q.val * V = colExtend n ℓ₂ V'' := by
    ext r j
    refine Fin.addCases (m := n) (n := ℓ₂)
      (motive := fun r ↦ (sk.Q.val * V) r j = colExtend n ℓ₂ V'' r j)
      (fun i₀ ↦ by simp [V'']) (fun i₁ ↦ ?_) r
    rw [colExtend_natAdd]
    have hv_mem : V.mulVecLin (Pi.single (M := fun _ ↦ F) j (1 : F)) ∈
        W₀.map sk.Q⁻¹.val.mulVecLin :=
      hsub ⟨Pi.single (M := fun _ ↦ F) j (1 : F), rfl⟩
    rcases Submodule.mem_map.mp hv_mem with ⟨w, hw, hw_eq⟩
    have hQw : sk.Q.val *ᵥ (V *ᵥ Pi.single (M := fun _ ↦ F) j (1 : F)) = w := by
      have h := congrArg sk.Q.val.mulVecLin hw_eq
      dsimp only [Matrix.mulVecLin_apply] at h
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec] at h
      exact h.symm
    have hentry : (sk.Q.val * V) (Fin.natAdd n i₁) j = w (Fin.natAdd n i₁) := by
      have hcol := congrFun hQw (Fin.natAdd n i₁)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hcol
      exact hcol
    rw [hentry]
    exact hW₀_zero w hw i₁
  have hV_eq : V = sk.Q⁻¹.val * colExtend n ℓ₂ V'' := by
    calc V = (sk.Q⁻¹.val * sk.Q.val) * V := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = sk.Q⁻¹.val * (sk.Q.val * V) := Matrix.mul_assoc _ _ _
      _ = sk.Q⁻¹.val * colExtend n ℓ₂ V'' := by rw [hQV]
  have hV''_rank : V''.rank = k + 1 := by
    calc V''.rank = (colExtend n ℓ₂ V'').rank := (rank_colExtend_eq V'').symm
      _ = (sk.Q.val * V).rank := by rw [hQV]
      _ = V.rank := rank_mul_gl_left sk.Q V
      _ = k + 1 := hV
  rw [hV_eq]
  exact isValidColComp_of_eq_inv_mul_colExtend sk hV''_rank

/-- In the Grassmannian `Gr(k + 1, n + ℓ₂)` (for `k + 1 ≤ n + ℓ₂`), the `n`-dimensional subspace
`W_Q` spanned by the first `n` columns of `Q⁻¹` yields column spaces satisfying the sufficient
validity condition `S ≤ W_Q` from `isValidColComp_of_range_le_targetColSpace` with strictly
positive Grassmannian denominator and exact relative size
`qBinom q n (k + 1) / qBinom q (n + ℓ₂) (k + 1)` (`article_asiacrypt.tex:412-418`). -/
theorem grassmannian_valid_colSpace_prob (F : Type*) [Field F] [Fintype F] (n ℓ₂ k : ℕ)
    (hk : k + 1 ≤ n + ℓ₂) (Q : GL (Fin (n + ℓ₂)) F) :
    let W₀ : Submodule F (Fin (n + ℓ₂) → F) :=
      Submodule.span F
        (Set.range (fun i : Fin n ↦ Pi.single (M := fun _ ↦ F) (Fin.castAdd ℓ₂ i) (1 : F)))
    let W_Q : Submodule F (Fin (n + ℓ₂) → F) := W₀.map Q⁻¹.val.mulVecLin
    0 < Nat.card {S : Submodule F (Fin (n + ℓ₂) → F) // Module.finrank F S = k + 1} ∧
    ((Nat.card {S : Submodule F (Fin (n + ℓ₂) → F) //
        S ≤ W_Q ∧ Module.finrank F S = k + 1} : ℝ) /
      (Nat.card {S : Submodule F (Fin (n + ℓ₂) → F) //
        Module.finrank F S = k + 1} : ℝ)) =
      qBinom (Fintype.card F : ℝ) n (k + 1) /
        qBinom (Fintype.card F : ℝ) (n + ℓ₂) (k + 1) := by
  intro W₀ W_Q
  have hli : LinearIndependent F
      (fun i : Fin n ↦ Pi.single (M := fun _ ↦ F) (Fin.castAdd ℓ₂ i) (1 : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc (Fin.castAdd ℓ₂ i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj
      have hne : Fin.castAdd ℓ₂ i ≠ Fin.castAdd ℓ₂ j := by
        intro h
        simp only [Fin.ext_iff, Fin.val_castAdd] at h
        exact hj (Fin.ext h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  have hinjQ : Function.Injective Q⁻¹.val.mulVecLin := by
    intro x y hxy
    have h := congrArg Q.val.mulVecLin hxy
    dsimp only [Matrix.mulVecLin_apply] at h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact h
  have hdim_WQ : Module.finrank F W_Q = n := by
    rw [(W₀.equivMapOfInjective _ hinjQ).finrank_eq.symm, finrank_span_eq_card hli,
      Fintype.card_fin]
  have hnum : Nat.card {S : Submodule F (Fin (n + ℓ₂) → F) //
      S ≤ W_Q ∧ Module.finrank F S = k + 1} = qBinom (Nat.card F) n (k + 1) := by
    rw [Submodule.natCard_le_and_finrank_eq W_Q (k + 1), hdim_WQ]
  have hden : Nat.card {S : Submodule F (Fin (n + ℓ₂) → F) //
      Module.finrank F S = k + 1} = qBinom (Nat.card F) (n + ℓ₂) (k + 1) := by
    simpa [Module.finrank_pi, Fintype.card_fin] using
      Submodule.natCard_finrank_eq (F := F) (V := Fin (n + ℓ₂) → F) (k + 1)
  have hden_pos : 0 < Nat.card {S : Submodule F (Fin (n + ℓ₂) → F) //
      Module.finrank F S = k + 1} := by
    have hpos : (0 : ℝ) < qBinom (Fintype.card F : ℝ) (n + ℓ₂) (k + 1) :=
      qBinom_pos (Nat.cast_nonneg _) hk
    rw [hden, Nat.card_eq_fintype_card]
    rw [← qBinom_natCast (R := ℝ) (Fintype.card F) (n + ℓ₂) (k + 1)] at hpos
    exact_mod_cast hpos
  refine ⟨hden_pos, ?_⟩
  rw [hnum, hden, Nat.card_eq_fintype_card, qBinom_natCast, qBinom_natCast]

/-- Exact upper bound `qBinom q n r / qBinom q (n + ℓ₂) r ≤ q⁻¹ ^ (r * ℓ₂)`
(`article_asiacrypt.tex:417`). -/
theorem qBinom_div_le_inv_pow {q : ℝ} (hq : 1 < q) (n ℓ₂ r : ℕ) :
    qBinom q n r / qBinom q (n + ℓ₂) r ≤ q⁻¹ ^ (r * ℓ₂) := by
  have hstep : ∀ d : ℕ, qBinom q n r ≤ q⁻¹ ^ (r * d) * qBinom q (n + d) r := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : qBinom q (n + d) r ≤ q⁻¹ ^ r * qBinom q (n + (d + 1)) r := by
        simpa [Nat.add_assoc] using qBinom_sub_one_le (q := q) (by linarith) (t := n + d + 1)
          (by omega) r
      calc qBinom q n r
          ≤ q⁻¹ ^ (r * d) * qBinom q (n + d) r := ih
        _ ≤ q⁻¹ ^ (r * d) * (q⁻¹ ^ r * qBinom q (n + (d + 1)) r) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
        _ = q⁻¹ ^ (r * (d + 1)) * qBinom q (n + (d + 1)) r := by
            rw [mul_add, mul_one, pow_add]; ring
  by_cases hr : r ≤ n + ℓ₂
  · have hpos : 0 < qBinom q (n + ℓ₂) r := qBinom_pos (by linarith) hr
    rw [div_le_iff₀ hpos]
    exact hstep ℓ₂
  · have hlt : n < r := by omega
    rw [qBinom_eq_zero_of_lt q hlt, zero_div]
    exact pow_nonneg (inv_nonneg.mpr (by linarith)) _

end Phase1ValidGuesses

section Phase2Modeling

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Coordinate-wise inverse word expansion `col_{F_{q^m}} = (Ψ_γ⁻¹)^{⊕ r}` sending a matrix
`M ∈ F^{m × r}` column-by-column to `E^r` (`article_asiacrypt.tex:433-440`). -/
noncomputable def colExpand {m r : ℕ} (γ : Module.Basis (Fin m) F E) :
    Matrix (Fin m) (Fin r) F ≃ₗ[F] (Fin r → E) :=
  (RankMetric.basisCoordMatrixLinearEquiv γ).symm

theorem colExpand_def {m r : ℕ} (γ : Module.Basis (Fin m) F E) :
    colExpand (r := r) γ = (RankMetric.basisCoordMatrixLinearEquiv γ).symm := by rfl

@[simp]
theorem colExpand_basisCoordMatrix {m r : ℕ} (γ : Module.Basis (Fin m) F E) (x : Fin r → E) :
    colExpand γ (RankMetric.basisCoordMatrix γ x) = x := by
  rw [colExpand_def, ← RankMetric.basisCoordMatrixLinearEquiv_apply γ]
  exact (RankMetric.basisCoordMatrixLinearEquiv γ).left_inv x

@[simp]
theorem basisCoordMatrix_colExpand {m r : ℕ} (γ : Module.Basis (Fin m) F E)
    (M : Matrix (Fin m) (Fin r) F) :
    RankMetric.basisCoordMatrix γ (colExpand γ M) = M := by
  rw [colExpand_def, ← RankMetric.basisCoordMatrixLinearEquiv_apply γ]
  exact (RankMetric.basisCoordMatrixLinearEquiv γ).right_inv M

@[simp]
theorem colExpand_apply {m r : ℕ} (γ : Module.Basis (Fin m) F E)
    (M : Matrix (Fin m) (Fin r) F) (j : Fin r) :
    colExpand γ M j = ∑ i : Fin m, M i j • γ i := by
  have h := RankMetric.col_basisCoordMatrix γ (colExpand γ M) j
  rw [basisCoordMatrix_colExpand] at h
  calc colExpand γ M j = ∑ i : Fin m, γ.repr (colExpand γ M j) i • γ i := (γ.sum_repr _).symm
    _ = ∑ i : Fin m, M i j • γ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← h, Matrix.col_apply]

/-- Hyperplane annihilator lemma for an `E`-hyperplane `D ≤ E^{k+1}`
(`article_asiacrypt.tex:441-464`): there exists a nonzero `h ∈ E^{k+1}`, unique up to
`Eˣ`-scaling, such that `D = {x | h ⬝ᵥ x = 0}`. -/
theorem exists_unique_hyperplane_normal {k : ℕ} (D : Submodule E (Fin (k + 1) → E))
    (hD : Module.finrank E D = k) :
    ∃ h : Fin (k + 1) → E, h ≠ 0 ∧
      (D : Set (Fin (k + 1) → E)) = {x : Fin (k + 1) → E | h ⬝ᵥ x = 0} ∧
      ∀ h' : Fin (k + 1) → E, h' ≠ 0 →
        (D : Set (Fin (k + 1) → E)) = {x : Fin (k + 1) → E | h' ⬝ᵥ x = 0} →
        ∃ c : Eˣ, h' = c.1 • h := by
  let b := Module.finBasisOfFinrankEq E D hD
  let evalD : (Fin (k + 1) → E) →ₗ[E] (Fin k → E) :=
    { toFun := fun h i ↦ h ⬝ᵥ (b i : Fin (k + 1) → E)
      map_add' := fun h₁ h₂ ↦ by ext i; exact add_dotProduct h₁ h₂ (b i).1
      map_smul' := fun c h ↦ by ext i; exact smul_dotProduct c h (b i).1 }
  have hrank : Module.finrank E (LinearMap.range evalD) ≤ k := by
    calc Module.finrank E (LinearMap.range evalD) ≤ Module.finrank E (Fin k → E) :=
          Submodule.finrank_le _
      _ = k := by simp
  have hker_pos : 0 < Module.finrank E (LinearMap.ker evalD) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalD
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hker_ne : LinearMap.ker evalD ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨h, hh_ker, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let dotH : (Fin (k + 1) → E) →ₗ[E] E :=
    { toFun := fun x ↦ h ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add h x y
      map_smul' := fun c x ↦ dotProduct_smul c h x }
  have hdot_le : D ≤ LinearMap.ker dotH := by
    intro x hx
    have hx_mem : (⟨x, hx⟩ : D) ∈ Submodule.span E (Set.range b) := by
      rw [b.span_eq]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_mem
    have hx_sum : x = ∑ i : Fin k, c i • (b i : Fin (k + 1) → E) := by
      have hc' := congrArg Subtype.val hc
      rw [Finsupp.sum_fintype c (fun i a ↦ a • b i) (fun _ ↦ zero_smul _ _)] at hc'
      simpa using hc'.symm
    change h ⬝ᵥ x = 0
    rw [hx_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [dotProduct_smul, show h ⬝ᵥ (b i : Fin (k + 1) → E) = evalD h i from rfl,
      LinearMap.mem_ker.mp hh_ker, Pi.zero_apply, smul_zero]
  have hdot_surj : Function.Surjective dotH := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hh_ne
    dsimp only [Pi.zero_apply] at hj
    intro a
    refine ⟨Pi.single j (a / h j), ?_⟩
    change h ⬝ᵥ Pi.single j (a / h j) = a
    rw [dotProduct, Finset.sum_eq_single j
      (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
      (fun hmem ↦ (hmem (Finset.mem_univ j)).elim)]
    simp [mul_div_cancel₀ a hj]
  have hdim_ker : Module.finrank E (LinearMap.ker dotH) = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dotH
    rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hD_eq : D = LinearMap.ker dotH :=
    Submodule.eq_of_le_of_finrank_eq hdot_le (hD.trans hdim_ker.symm)
  have hset : (D : Set (Fin (k + 1) → E)) = {x : Fin (k + 1) → E | h ⬝ᵥ x = 0} := by
    ext x
    rw [SetLike.mem_coe, hD_eq, LinearMap.mem_ker]
    rfl
  refine ⟨h, hh_ne, hset, ?_⟩
  intro h' _ hset'
  have hw_orth : ∀ x, h ⬝ᵥ x = 0 → h' ⬝ᵥ x = 0 := by
    intro x hx
    have hxD : x ∈ (D : Set (Fin (k + 1) → E)) := by rw [hset]; exact hx
    rw [hset'] at hxD
    exact hxD
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hh_ne
  dsimp only [Pi.zero_apply] at hj₀
  let c₀ := h' j₀ / h j₀
  have hdiff : h' - c₀ • h = 0 := by
    ext j
    have htest : h ⬝ᵥ (h j • Pi.single j₀ 1 - h j₀ • Pi.single j 1) = 0 := by
      simp [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_comm, sub_self]
    have hw_test := hw_orth _ htest
    simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one] at hw_test
    have hrel : h' j₀ * h j - h' j * h j₀ = 0 := by simpa [mul_comm] using hw_test
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c₀]
    have hrewrite : h' j - h' j₀ / h j₀ * h j = (h' j * h j₀ - h' j₀ * h j) / h j₀ := by
      field_simp [hj₀]
    rw [hrewrite, show h' j * h j₀ - h' j₀ * h j = 0 by linear_combination -hrel, zero_div]
  have h'eq : h' = c₀ • h := sub_eq_zero.mp hdiff
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    apply ‹h' ≠ 0›
    rw [h'eq, hc0, zero_smul]
  exact ⟨Units.mk0 c₀ hc₀_ne, h'eq⟩

/-- Right-equivalence version of Proposition `prop:main_prop` (`article_asiacrypt.tex:441-464`):
if `S` is right-equivalent to `Ψ_γ(G_g(k+1, k, m))` for fixed `γ`, then `col_γ(S)` is the
hyperplane orthogonal to a nonzero `h ∈ E^{k+1}` unique up to `Eˣ`-scaling. -/
theorem prop_main_prop_rightEquiv [Fintype F] {m k : ℕ} (γ : Module.Basis (Fin m) F E)
    {g : Fin (k + 1) → E} (hg : LinearIndependent F g) (R : GL (Fin (k + 1)) F)
    {S : Submodule F (Matrix (Fin m) (Fin (k + 1)) F)}
    (hS : S = (RankMetric.matrixGabidulinCode γ g k).map
      (mulLeftRightMap (1 : Matrix (Fin m) (Fin m) F) R.val)) :
    ∃ h : Fin (k + 1) → E, h ≠ 0 ∧
      ((S.map (colExpand γ).toLinearMap : Submodule F (Fin (k + 1) → E)) : Set (Fin (k + 1) → E)) =
        {x : Fin (k + 1) → E | h ⬝ᵥ x = 0} ∧
      ∀ h' : Fin (k + 1) → E, h' ≠ 0 →
        ((S.map (colExpand γ).toLinearMap : Submodule F (Fin (k + 1) → E)) :
            Set (Fin (k + 1) → E)) =
          {x : Fin (k + 1) → E | h' ⬝ᵥ x = 0} →
        ∃ c : Eˣ, h' = c.1 • h := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  let T : (Fin (k + 1) → E) →ₗ[E] (Fin (k + 1) → E) :=
    Matrix.mulVecLin (R.val.transpose.map (algebraMap F E))
  let D : Submodule E (Fin (k + 1) → E) := (RankMetric.gabidulinCode F g k).map T
  have hT_inj : Function.Injective T := by
    intro x y hxy
    have hmul : R.val.transpose.map (algebraMap F E) *ᵥ x =
        R.val.transpose.map (algebraMap F E) *ᵥ y := hxy
    have hinv := congrArg (fun z ↦ (R⁻¹).val.transpose.map (algebraMap F E) *ᵥ z) hmul
    have hid : (R⁻¹).val.transpose.map (algebraMap F E) *
        R.val.transpose.map (algebraMap F E) = 1 := by
      rw [← Matrix.map_mul, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one, Matrix.map_one (algebraMap F E) (map_zero _) (map_one _)]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hid, Matrix.one_mulVec,
      Matrix.one_mulVec] at hinv
    exact hinv
  have hD_dim : Module.finrank E D = k := by
    rw [((RankMetric.gabidulinCode F g k).equivMapOfInjective T hT_inj).finrank_eq.symm]
    exact RankMetric.finrank_gabidulinCode hg (by simp)
  have hcol_R : ∀ (y : Fin (k + 1) → E) (j : Fin (k + 1)),
      colExpand γ (RankMetric.basisCoordMatrix γ y * R.val) j =
        ∑ s : Fin (k + 1), algebraMap F E (R.val s j) * y s := by
    intro y j
    rw [colExpand_apply]
    simp only [RankMetric.basisCoordMatrix_apply, Matrix.mul_apply]
    calc ∑ i : Fin m, (∑ s : Fin (k + 1), γ.repr (y s) i * R.val s j) • γ i
        = ∑ i : Fin m, ∑ s : Fin (k + 1), (γ.repr (y s) i * R.val s j) • γ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul]
      _ = ∑ s : Fin (k + 1), R.val s j • (∑ i : Fin m, γ.repr (y s) i • γ i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm, mul_smul]
      _ = ∑ s : Fin (k + 1), algebraMap F E (R.val s j) * y s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [γ.sum_repr, Algebra.smul_def]
  have hmap : ((S.map (colExpand γ).toLinearMap : Submodule F (Fin (k + 1) → E)) :
      Set (Fin (k + 1) → E)) = (D : Set (Fin (k + 1) → E)) := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe, hS, mulLeftRightMap_apply,
      Matrix.one_mul, RankMetric.mem_matrixGabidulinCode_iff]
    constructor
    · rintro ⟨_, ⟨A, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      ext j
      rw [hcol_R y j]
      simp [T, Matrix.mulVec, dotProduct]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨RankMetric.basisCoordMatrix γ y * R.val, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      ext j
      rw [hcol_R y j]
      simp [T, Matrix.mulVec, dotProduct]
  obtain ⟨h, hh_ne, hD_set, huniq⟩ := exists_unique_hyperplane_normal D hD_dim
  refine ⟨h, hh_ne, hmap.trans hD_set, fun h' hh'_ne hset' ↦
    huniq h' hh'_ne (hmap.symm.trans hset')⟩

/-- Quotient-representative version of Proposition `prop:main_prop`
(`article_asiacrypt.tex:441-464`): if `S_{U,V}` is equivalent to `Ψ_γ(G_g(k+1, k, m))`, then
choosing the left representative `U' = L * U` in the same class `[(U, V)]` ensures
`col_γ(S_{U', V})` is an `E`-hyperplane. -/
theorem prop_main_prop_quotient [Fintype F] {m n k ℓ₁ ℓ₂ : ℕ}
    (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F))
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F)
    (γ : Module.Basis (Fin m) F E) {g : Fin (k + 1) → E} (hg : LinearIndependent F g)
    (heq : IsMatrixCodeEquiv (compressedCode C U V) (RankMetric.matrixGabidulinCode γ g k)) :
    ∃ L : GL (Fin m) F, CompressionPairRel (L.val * U, V) (U, V) ∧
      ∃ h : Fin (k + 1) → E, h ≠ 0 ∧
        (((compressedCode C (L.val * U) V).map (colExpand γ).toLinearMap :
            Submodule F (Fin (k + 1) → E)) : Set (Fin (k + 1) → E)) =
          {x : Fin (k + 1) → E | h ⬝ᵥ x = 0} ∧
        ∀ h' : Fin (k + 1) → E, h' ≠ 0 →
          (((compressedCode C (L.val * U) V).map (colExpand γ).toLinearMap :
              Submodule F (Fin (k + 1) → E)) : Set (Fin (k + 1) → E)) =
            {x : Fin (k + 1) → E | h' ⬝ᵥ x = 0} →
          ∃ c : Eˣ, h' = c.1 • h := by
  rw [isMatrixCodeEquiv_def] at heq
  rcases heq with ⟨L, R, hLR⟩
  have hS : compressedCode C (L.val * U) V =
      (RankMetric.matrixGabidulinCode γ g k).map
        (mulLeftRightMap (1 : Matrix (Fin m) (Fin m) F) R⁻¹.val) := by
    rw [compressedCode_eq_mulLeftRight_of_pair C L 1 rfl (by rw [Units.val_one, Matrix.mul_one])]
    ext Y
    simp only [Submodule.mem_map, mulLeftRightMap_apply, Matrix.one_mul]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      have hmem : L.val * Z * R.val ∈ RankMetric.matrixGabidulinCode γ g k := by
        rw [hLR, Submodule.mem_map]
        exact ⟨Z, hZ, mulLeftRightMap_apply L.val R.val Z⟩
      refine ⟨L.val * Z * R.val, hmem, ?_⟩
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    · rintro ⟨X, hX, rfl⟩
      rw [hLR, Submodule.mem_map] at hX
      rcases hX with ⟨Z, hZ, hZX⟩
      rw [mulLeftRightMap_apply] at hZX
      refine ⟨Z, hZ, ?_⟩
      rw [← hZX, Units.val_one, Matrix.mul_one, Matrix.mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.mul_one]
  obtain ⟨h, hh_ne, hset, huniq⟩ := prop_main_prop_rightEquiv γ hg R⁻¹ hS
  exact ⟨L, ⟨L, 1, rfl, by rw [Units.val_one, Matrix.mul_one]⟩, h, hh_ne, hset, huniq⟩

/-- Linearized coefficient matrix `A(V) ∈ F^{(m*k) × ((k+1)*(m+ℓ₁))}` of system
`eq:linearized-Fqm` (`article_asiacrypt.tex:503-520`). -/
noncomputable def systemMatrix {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    Matrix (Fin (m * k)) (Fin ((k + 1) * (m + ℓ₁))) F :=
  Matrix.of fun i col ↦
    let p := finProdFinEquiv.symm col
    (c i * V) p.2 p.1

@[simp]
theorem systemMatrix_apply {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F)
    (i : Fin (m * k)) (j : Fin (k + 1)) (s : Fin (m + ℓ₁)) :
    systemMatrix c V i (finProdFinEquiv (j, s)) = (c i * V) s j := by
  rw [systemMatrix, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

/-- Equivalence between the bilinear hyperplane constraint `⟨h, col_γ(U c_i V)⟩ = 0` (`eq:main`,
`eq:hyperplaneconstraint`) and membership of `vec(h uᵀ)` in `ker_E(A(V))` (`eq:linearized-Fqm`)
(`article_asiacrypt.tex:467-520`). -/
theorem hyperplane_eq_systemMatrix_iff {m n k ℓ₁ ℓ₂ : ℕ} (γ : Module.Basis (Fin m) F E)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F)
    (h : Fin (k + 1) → E) :
    (∀ i : Fin (m * k), h ⬝ᵥ colExpand γ (U * c i * V) = 0) ↔
      ((systemMatrix c V).map (algebraMap F E)) *ᵥ
        vecMat (k + 1) (m + ℓ₁) (Matrix.vecMulVec h (colExpand γ U)) = 0 := by
  have heq : ∀ i : Fin (m * k),
      (((systemMatrix c V).map (algebraMap F E)) *ᵥ
          vecMat (k + 1) (m + ℓ₁) (Matrix.vecMulVec h (colExpand γ U))) i =
        h ⬝ᵥ colExpand γ (U * c i * V) := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.map_apply]
    rw [← Equiv.sum_comp finProdFinEquiv
      (fun col ↦ algebraMap F E (systemMatrix c V i col) *
        vecMat (k + 1) (m + ℓ₁) (Matrix.vecMulVec h (colExpand γ U)) col)]
    rw [Fintype.sum_prod_type]
    change ∑ j : Fin (k + 1), ∑ s : Fin (m + ℓ₁),
        algebraMap F E (systemMatrix c V i (finProdFinEquiv (j, s))) *
          vecMat (k + 1) (m + ℓ₁) (Matrix.vecMulVec h (colExpand γ U))
            (finProdFinEquiv (j, s)) =
      ∑ j : Fin (k + 1), h j * colExpand γ (U * c i * V) j
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [colExpand_apply]
    simp_rw [systemMatrix_apply, vecMat_apply_prod, Matrix.vecMulVec_apply, Matrix.mul_assoc]
    calc ∑ s : Fin (m + ℓ₁), algebraMap F E ((c i * V) s j) * (h j * colExpand γ U s)
        = h j * ∑ s : Fin (m + ℓ₁), algebraMap F E ((c i * V) s j) *
            ∑ r : Fin m, U r s • γ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [colExpand_apply]
          ring
      _ = h j * ∑ r : Fin m, (U * (c i * V)) r j • γ r := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Algebra.smul_def, smul_smul, mul_comm ((c i * V) s j)]
  constructor
  · intro hh
    ext i
    rw [heq i, hh i, Pi.zero_apply]
  · intro hh i
    have hi := congrFun hh i
    rwa [heq i, Pi.zero_apply] at hi

end Phase2Modeling

end Papers.arxiv_2608_03328
