module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, R. N. Mohapatra,
   Jen-Chih Yao, "The structure of optimal dual frames for probabilistic erasures under
   Hilbert--Schmidt norm", arXiv:2606.14002, https://arxiv.org/abs/2606.14002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankhadeep Mondal, R. N. Mohapatra, and Jen-Chih Yao, "The structure of optimal dual frames for
probabilistic erasures under Hilbert--Schmidt norm", arXiv:2606.14002 (v1),
https://arxiv.org/abs/2606.14002. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_14002/README.md.
-/

public import Papers.arxiv_2606_14002.OptimalDual

/-!
# Geometry of Optimal Dual Sets and Non-Canonical Optimal Dual Benchmark

Topological and convexity properties of `m`-erasure probabilistic optimal dual sets, a
zero-vector counterexample showing the necessity of
nonzero frame vectors for boundedness and compactness, and the concrete `ℝ³` benchmark whose unique
`1`-erasure probabilistic optimal dual frame is non-canonical, from Section 3 (lines 655--847) of
Mondal--Mohapatra--Yao (`arXiv:2606.14002v1`).

## Main declarations

* Geometry & topology of optimal dual sets:
  `Papers.arxiv_2606_14002.optDualSet_subset_dualFrameSet`,
  `Papers.arxiv_2606_14002.isClosed_optDualSet`, `Papers.arxiv_2606_14002.convex_optDualSet`,
  `Papers.arxiv_2606_14002.optDualSet_nonempty`, `Papers.arxiv_2606_14002.isCompact_optDualSet`,
  `Papers.arxiv_2606_14002.isBounded_optDualSet`, `Papers.arxiv_2606_14002.zeroVecFrame`,
  `Papers.arxiv_2606_14002.zeroVecProbs`, `Papers.arxiv_2606_14002.zeroVecWeights`,
  `Papers.arxiv_2606_14002.zeroVecDual`, `Papers.arxiv_2606_14002.isParseval_zeroVecFrame`,
  `Papers.arxiv_2606_14002.isFrame_zeroVecFrame`,
  `Papers.arxiv_2606_14002.isProbErasureDist_zeroVecProbs`,
  `Papers.arxiv_2606_14002.isWeightSeq_zeroVecWeights`,
  `Papers.arxiv_2606_14002.optDualSet_zeroVecFrame_eq_range`,
  `Papers.arxiv_2606_14002.not_isBounded_optDualSet_zeroVecFrame`,
  `Papers.arxiv_2606_14002.not_isCompact_optDualSet_zeroVecFrame`.
* Non-canonical `1`-erasure optimal dual benchmark on `ℝ³`:
  `Papers.arxiv_2606_14002.exampleThreePointTwelveFrame`,
  `Papers.arxiv_2606_14002.exampleThreePointTwelveProbs`,
  `Papers.arxiv_2606_14002.exampleThreePointTwelveWeights`,
  `Papers.arxiv_2606_14002.exampleThreePointTwelveDualParam`,
  `Papers.arxiv_2606_14002.exampleThreePointTwelveSymOp`,
  `Papers.arxiv_2606_14002.exampleThreePointTwelveOptCoord`,
  `Papers.arxiv_2606_14002.exampleThreePointTwelveOptDual`,
  `Papers.arxiv_2606_14002.isFrame_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.isProbErasureDist_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.isWeightSeq_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.canonDual_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.isDualFrame_exampleThreePointTwelve_iff`,
  `Papers.arxiv_2606_14002.probErasureError_one_symOp_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.probErasureError_one_symmetrize_le_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.probErasureError_one_diag_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.probErasureError_one_canonDual_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.probErasureError_one_exampleThreePointTwelveOptDual_lt`,
  `Papers.arxiv_2606_14002.not_isProbOptDual_one_canonDual_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.optDualSet_one_exampleThreePointTwelve`.

## Source correspondence

Corresponds to Section 3 (lines 655--847) of `arXiv:2606.14002v1`:
* `\label{prop:topological-m-optimal}` (lines 657--715):
  `Papers.arxiv_2606_14002.optDualSet_subset_dualFrameSet`,
  `Papers.arxiv_2606_14002.isClosed_optDualSet`, `Papers.arxiv_2606_14002.convex_optDualSet`,
  `Papers.arxiv_2606_14002.optDualSet_nonempty`, `Papers.arxiv_2606_14002.isCompact_optDualSet`,
  `Papers.arxiv_2606_14002.isBounded_optDualSet`,
  `Papers.arxiv_2606_14002.not_isBounded_optDualSet_zeroVecFrame`,
  `Papers.arxiv_2606_14002.not_isCompact_optDualSet_zeroVecFrame`.
* Unlabelled example (lines 719--847): `Papers.arxiv_2606_14002.exampleThreePointTwelveFrame`,
  `Papers.arxiv_2606_14002.canonDual_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.isDualFrame_exampleThreePointTwelve_iff`,
  `Papers.arxiv_2606_14002.probErasureError_one_symOp_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.probErasureError_one_symmetrize_le_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.probErasureError_one_diag_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.probErasureError_one_canonDual_exampleThreePointTwelve`,
  `Papers.arxiv_2606_14002.probErasureError_one_exampleThreePointTwelveOptDual_lt`,
  `Papers.arxiv_2606_14002.optDualSet_one_exampleThreePointTwelve`.

## Formalization Notes

In `\label{prop:topological-m-optimal}` (lines 657--660) of `arXiv:2606.14002v1`, boundedness and
compactness of the `m`-optimal dual set require every frame vector to be nonzero (implicitly used
on lines 689--692); `Papers.arxiv_2606_14002.zeroVecFrame` on `ℝ²` shows that a zero frame vector
makes `Papers.arxiv_2606_14002.optDualSet` unbounded and non-compact for every `m`
(`Papers.arxiv_2606_14002.not_isBounded_optDualSet_zeroVecFrame`,
`Papers.arxiv_2606_14002.not_isCompact_optDualSet_zeroVecFrame`), while closedness and convexity
hold unconditionally and all five properties hold when `∀ i, F i ≠ 0` and `∀ i, 0 < q i`.
-/

@[expose] public section

namespace Papers.arxiv_2606_14002

noncomputable section

open FiniteFrame Module
open scoped InnerProductSpace InnerProduct

/-! ### Topological and Convexity Structure of `m`-Erasure Optimal Dual Sets -/

section OptimalDualTopology
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
/-- Every `m`-erasure optimal dual set is contained in `dualFrameSet 𝕜 F`. -/
theorem optDualSet_subset_dualFrameSet [Fintype ι] (F : ι → E) (q : ι → ℝ) (m : ℕ) :
    optDualSet 𝕜 F q m ⊆ dualFrameSet 𝕜 F := fun _ hG ↦ IsProbOptDual.isDualFrame hG
private theorem probErasureError_eq_zero_of_gt [Fintype ι] (F G : ι → E) (q : ι → ℝ) {k : ℕ}
    (hk : ¬ k ≤ Fintype.card ι) : probErasureError 𝕜 F G q k = 0 := by
  have hempty : {r : ℝ | ∃ Λ : Finset ι, Λ.card = k ∧
      r = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ)} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun Λ hΛ _ ↦ hk (hΛ ▸ Finset.card_le_univ Λ)
  rw [probErasureError_def, hempty, Real.sSup_empty]
private theorem continuous_probErasureError_all [Finite ι] (F : ι → E) (q : ι → ℝ) (k : ℕ) :
    Continuous fun G : ι → E ↦ probErasureError 𝕜 F G q k := by
  let := Fintype.ofFinite ι
  by_cases hk : k ≤ Fintype.card ι
  · exact continuous_probErasureError F q hk
  · exact continuous_const.congr fun G ↦ (probErasureError_eq_zero_of_gt F G q hk).symm
private theorem convexOn_probErasureError_all [Finite ι] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (F : ι → E) (q : ι → ℝ) (k : ℕ) :
    ConvexOn ℝ Set.univ fun G : ι → E ↦ probErasureError 𝕜 F G q k := by
  let := Fintype.ofFinite ι
  by_cases hk : k ≤ Fintype.card ι
  · exact convexOn_probErasureError F q hk
  · refine ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp [probErasureError_eq_zero_of_gt F _ q hk]
/-- Unconditional closedness of `optDualSet 𝕜 F q m` for every `m : ℕ`. -/
theorem isClosed_optDualSet [Fintype ι] (F : ι → E) (q : ι → ℝ) (m : ℕ) :
    IsClosed (optDualSet 𝕜 F q m) := by
  induction m with
  | zero => exact isClosed_dualFrameSet F
  | succ k ih =>
    exact ih.inter (isClosed_eq (continuous_probErasureError_all F q (k + 1)) continuous_const)
/-- Unconditional convexity of `optDualSet 𝕜 F q m` over `ℝ` for every `m : ℕ`. -/
theorem convex_optDualSet [Fintype ι] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (F : ι → E) (q : ι → ℝ) (m : ℕ) :
    Convex ℝ (optDualSet 𝕜 F q m) := by
  induction m with
  | zero => exact convex_dualFrameSet F
  | succ k ih =>
    intro G₁ hG₁ G₂ hG₂ a b ha hb hab
    rw [← isProbOptDual_iff, isProbOptDual_succ_iff] at hG₁ hG₂ ⊢
    have hcomb := ih hG₁.1 hG₂.1 ha hb hab
    refine ⟨hcomb, le_antisymm ?_ (optProbErasureError_le hcomb)⟩
    have hcvx := (convexOn_probErasureError_all (𝕜 := 𝕜) F q (k + 1)).2
      (Set.mem_univ G₁) (Set.mem_univ G₂) ha hb hab
    dsimp only at hcvx
    calc probErasureError 𝕜 F (a • G₁ + b • G₂) q (k + 1)
        ≤ a * probErasureError 𝕜 F G₁ q (k + 1) + b * probErasureError 𝕜 F G₂ q (k + 1) := hcvx
      _ = (a + b) * optProbErasureError 𝕜 F q (k + 1) := by rw [hG₁.2, hG₂.2]; ring
      _ = optProbErasureError 𝕜 F q (k + 1) := by rw [hab, one_mul]
private theorem isBounded_sublevel_probErasureError_one [Finite ι] {F : ι → E} {q : ι → ℝ}
    (hFne : ∀ i, F i ≠ 0) (hq : ∀ i, 0 < q i) (C : ℝ) :
    Bornology.IsBounded {G : ι → E | probErasureError 𝕜 F G q 1 ≤ C} := by
  let := Fintype.ofFinite ι
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ j : ι, |C| / (q j * ‖F j‖), fun G hG ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦
    div_nonneg (abs_nonneg C) (mul_pos (hq j) (norm_pos_iff.mpr (hFne j))).le)).mpr fun i ↦ ?_
  have hqF_pos : 0 < q i * ‖F i‖ := mul_pos (hq i) (norm_pos_iff.mpr (hFne i))
  have hi_le : ‖G i‖ ≤ |C| / (q i * ‖F i‖) := (le_div_iff₀' hqF_pos).mpr
    (((le_probErasureError_one (𝕜 := 𝕜) F G (hq i).le).trans hG).trans (le_abs_self C))
  exact hi_le.trans (Finset.single_le_sum
    (fun j _ ↦ div_nonneg (abs_nonneg C) (mul_pos (hq j) (norm_pos_iff.mpr (hFne j))).le)
    (Finset.mem_univ i))
variable [Fintype ι]
private theorem nonempty_and_isCompact_optDualSet_aux {F : ι → E} {q : ι → ℝ}
    (hF : IsFrame 𝕜 F) (hFne : ∀ i, F i ≠ 0) (hq : ∀ i, 0 < q i) :
    ∀ k : ℕ, (optDualSet 𝕜 F q (k + 1)).Nonempty ∧ IsCompact (optDualSet 𝕜 F q (k + 1))
  | 0 => by
    have : ProperSpace E := FiniteDimensional.proper 𝕜 E
    set C₀ := probErasureError 𝕜 F (canonDual 𝕜 F) q 1
    set K := dualFrameSet 𝕜 F ∩ {G : ι → E | probErasureError 𝕜 F G q 1 ≤ C₀}
    have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_dualFrameSet (𝕜 := 𝕜) F).inter
        (isClosed_le (continuous_probErasureError_all (𝕜 := 𝕜) F q 1) continuous_const))
      ((isBounded_sublevel_probErasureError_one (𝕜 := 𝕜) hFne hq C₀).subset Set.inter_subset_right)
    have hK_ne : K.Nonempty := ⟨canonDual 𝕜 F, canonDual_mem_dualFrameSet hF,
      show probErasureError 𝕜 F (canonDual 𝕜 F) q 1 ≤ C₀ from le_rfl⟩
    obtain ⟨G₀, hG₀K, hG₀min⟩ := hK_compact.exists_isMinOn hK_ne
      (continuous_probErasureError_all (𝕜 := 𝕜) F q 1).continuousOn
    have hG₀opt : G₀ ∈ optDualSet 𝕜 F q 1 := isProbOptDual_one_iff.mpr ⟨hG₀K.1, fun H hH ↦ by
      by_cases hHC₀ : probErasureError 𝕜 F H q 1 ≤ C₀
      · exact hG₀min ⟨hH, hHC₀⟩
      · exact hG₀K.2.trans (le_of_not_ge hHC₀)⟩
    have hsub : optDualSet 𝕜 F q 1 ⊆ K := fun G hG ↦ by
      rw [← isProbOptDual_iff, isProbOptDual_one_iff] at hG
      exact ⟨hG.1, hG.2 (canonDual 𝕜 F) (isDualFrame_canonDual hF)⟩
    exact ⟨⟨G₀, hG₀opt⟩, hK_compact.of_isClosed_subset (isClosed_optDualSet (𝕜 := 𝕜) F q 1) hsub⟩
  | k + 1 => by
    obtain ⟨hne, hcomp⟩ := nonempty_and_isCompact_optDualSet_aux hF hFne hq k
    obtain ⟨G₀, hG₀_mem, hG₀_min⟩ := hcomp.exists_isMinOn hne
      (continuous_probErasureError_all (𝕜 := 𝕜) F q (k + 2)).continuousOn
    exact ⟨⟨G₀, isProbOptDual_succ_iff_le.mpr ⟨hG₀_mem, fun H hH ↦ hG₀_min hH⟩⟩,
      hcomp.of_isClosed_subset (isClosed_optDualSet (𝕜 := 𝕜) F q (k + 2)) fun _ h ↦ h.1⟩
/-- Nonemptiness of `optDualSet 𝕜 F q m` for every `m : ℕ` when `F` is a frame of nonzero vectors
with positive weights `q`. -/
theorem optDualSet_nonempty {F : ι → E} {q : ι → ℝ} (hF : IsFrame 𝕜 F) (hFne : ∀ i, F i ≠ 0)
    (hq : ∀ i, 0 < q i) (m : ℕ) : (optDualSet 𝕜 F q m).Nonempty := by
  rcases m with _ | k
  · exact dualFrameSet_nonempty hF
  · exact (nonempty_and_isCompact_optDualSet_aux hF hFne hq k).1
/-- Compactness of `optDualSet 𝕜 F q m` for `m ≥ 1` when `F` is a frame of nonzero vectors with
positive weights `q`. -/
theorem isCompact_optDualSet {F : ι → E} {q : ι → ℝ} (hF : IsFrame 𝕜 F) (hFne : ∀ i, F i ≠ 0)
    (hq : ∀ i, 0 < q i) {m : ℕ} (hm : 1 ≤ m) : IsCompact (optDualSet 𝕜 F q m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (nonempty_and_isCompact_optDualSet_aux hF hFne hq k).2
/-- Boundedness of `optDualSet 𝕜 F q m` for `m ≥ 1` when `F` is a frame of nonzero vectors with
positive weights `q`. -/
theorem isBounded_optDualSet {F : ι → E} {q : ι → ℝ} (hF : IsFrame 𝕜 F) (hFne : ∀ i, F i ≠ 0)
    (hq : ∀ i, 0 < q i) {m : ℕ} (hm : 1 ≤ m) : Bornology.IsBounded (optDualSet 𝕜 F q m) :=
  (isCompact_optDualSet hF hFne hq hm).isBounded
end OptimalDualTopology

section ZeroVecCounterexample
private theorem norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
private theorem norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
/-- Parseval frame `![(1, 0), (0, 1), (0, 0)]` on `EuclideanSpace ℝ (Fin 2)` containing a zero
vector. -/
def zeroVecFrame : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], 0]
/-- Uniform erasure probability vector `1 / 3` on `Fin 3`. -/
def zeroVecProbs : Fin 3 → ℝ := fun _ ↦ 1 / 3
/-- Associated weight sequence `probWeightSeq 2 zeroVecProbs` (`= 3 / 2`) on `Fin 3`. -/
def zeroVecWeights : Fin 3 → ℝ := probWeightSeq 2 zeroVecProbs
/-- Dual frame family `![(1, 0), (0, 1), u]` parameterized by an arbitrary vector `u ∈ ℝ²`. -/
def zeroVecDual (u : EuclideanSpace ℝ (Fin 2)) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], u]
/-- `zeroVecFrame` is a Parseval frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isParseval_zeroVecFrame : IsParseval ℝ zeroVecFrame := by
  rw [isParseval_iff]; intro x; rw [Fin.sum_univ_three, norm_sq_finTwo, zeroVecFrame]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_zero_left,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]; ring
/-- `zeroVecFrame` is a finite frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_zeroVecFrame : IsFrame ℝ zeroVecFrame := isParseval_zeroVecFrame.isFrame
/-- `zeroVecProbs` is a probabilistic erasure distribution on `Fin 3`. -/
theorem isProbErasureDist_zeroVecProbs : IsProbErasureDist zeroVecProbs := by
  simp only [isProbErasureDist_iff, Fin.sum_univ_three, zeroVecProbs]
  exact ⟨fun _ ↦ by norm_num, by norm_num⟩
/-- `zeroVecWeights` is a weight number sequence for dimension `2`. -/
theorem isWeightSeq_zeroVecWeights : IsWeightSeq 2 zeroVecWeights :=
  isProbErasureDist_zeroVecProbs.isWeightSeq_probWeightSeq (by decide)
private theorem dualFrameSet_zeroVecFrame :
    dualFrameSet ℝ zeroVecFrame = Set.range zeroVecDual := by
  ext G; rw [mem_dualFrameSet_iff, isDualFrame_iff_synthesis_comp_analysis]
  refine ⟨fun ⟨_, hid⟩ ↦ ⟨G 2, ?_⟩, ?_⟩
  · have h0 := LinearMap.congr_fun hid (WithLp.toLp 2 ![1, 0])
    have h1 := LinearMap.congr_fun hid (WithLp.toLp 2 ![0, 1])
    simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
      LinearMap.id_apply, Fin.sum_univ_three, zeroVecFrame,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at h0 h1
    funext i; rw [zeroVecDual]; fin_cases i
    · simpa using h0.symm
    · simpa using h1.symm
    · rfl
  · rintro ⟨u, rfl⟩; refine ⟨isFrame_zeroVecFrame, LinearMap.ext fun x ↦ ?_⟩; ext k
    simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
      LinearMap.id_apply, Fin.sum_univ_three, zeroVecFrame, zeroVecDual,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases k <;> simp
private theorem probErasureError_zeroVecDual_eq (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    probErasureError ℝ zeroVecFrame (zeroVecDual u) zeroVecWeights k =
      probErasureError ℝ zeroVecFrame (zeroVecDual 0) zeroVecWeights k := by
  have hop : ∀ Λ : Finset (Fin 3),
      probErrorOp ℝ zeroVecFrame (zeroVecDual u) zeroVecWeights Λ =
        probErrorOp ℝ zeroVecFrame (zeroVecDual 0) zeroVecWeights Λ := fun Λ ↦ by
    refine LinearMap.ext fun x ↦ ?_; simp only [probErrorOp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> simp [zeroVecFrame, zeroVecDual]
  simp only [probErasureError_def, hop]
/-- For all `m`, `optDualSet ℝ zeroVecFrame zeroVecWeights m` equals `Set.range zeroVecDual`. -/
theorem optDualSet_zeroVecFrame_eq_range (m : ℕ) :
    optDualSet ℝ zeroVecFrame zeroVecWeights m = Set.range zeroVecDual := by
  induction m with
  | zero => exact dualFrameSet_zeroVecFrame
  | succ k ih =>
    ext G; rw [← isProbOptDual_iff, isProbOptDual_succ_iff_le, isProbOptDual_iff, ih]
    refine ⟨fun h ↦ h.1, fun ⟨u, hu⟩ ↦ ⟨⟨u, hu⟩, fun H hH ↦ ?_⟩⟩
    rw [isProbOptDual_iff, ih] at hH; obtain ⟨v, rfl⟩ := hH; subst hu
    rw [probErasureError_zeroVecDual_eq u, probErasureError_zeroVecDual_eq v]
/-- Unboundedness of `optDualSet ℝ zeroVecFrame zeroVecWeights m` for every `m : ℕ`. -/
theorem not_isBounded_optDualSet_zeroVecFrame (m : ℕ) :
    ¬ Bornology.IsBounded (optDualSet ℝ zeroVecFrame zeroVecWeights m) := by
  rw [optDualSet_zeroVecFrame_eq_range, isBounded_iff_forall_norm_le]; rintro ⟨R, hR⟩
  set c : ℝ := max R 0 + 1; set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, 0]
  have hu_norm : ‖u‖ = c := (sq_eq_sq₀ (norm_nonneg u) (by positivity)).mp
    (by rw [norm_sq_finTwo]; simp [u])
  have hle1 : ‖u‖ ≤ ‖zeroVecDual u‖ := by
    simpa [zeroVecDual] using norm_le_pi_norm (zeroVecDual u) 2
  linarith [hR (zeroVecDual u) ⟨u, rfl⟩, le_max_left R 0]
/-- Non-compactness of `optDualSet ℝ zeroVecFrame zeroVecWeights m` for every `m : ℕ`. -/
theorem not_isCompact_optDualSet_zeroVecFrame (m : ℕ) :
    ¬ IsCompact (optDualSet ℝ zeroVecFrame zeroVecWeights m) := fun h ↦
  not_isBounded_optDualSet_zeroVecFrame m h.isBounded
end ZeroVecCounterexample

/-! ### Non-Canonical Unique `1`-Erasure Optimal Dual Benchmark on `EuclideanSpace ℝ (Fin 3)` -/

section ExampleThreePointTwelve
/-- The `4`-element frame `![(1, 0, 0), (0, 1, 0), (-2, 1, 1), (1, -2, -1)]` in `ℝ³`. -/
def exampleThreePointTwelveFrame : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![-2, 1, 1], WithLp.toLp 2 ![1, -2, -1]]
/-- Erasure probability vector `![1 / 6, 1 / 6, 1 / 3, 1 / 3]` on `Fin 4`. -/
def exampleThreePointTwelveProbs : Fin 4 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3]
/-- Associated weight sequence `probWeightSeq 3 exampleThreePointTwelveProbs` on `Fin 4`. -/
def exampleThreePointTwelveWeights : Fin 4 → ℝ := probWeightSeq 3 exampleThreePointTwelveProbs
private theorem exampleThreePointTwelveWeights_eq :
    exampleThreePointTwelveWeights = ![6 / 5, 6 / 5, 3 / 2, 3 / 2] := by
  ext i; rw [exampleThreePointTwelveWeights, probWeightSeq_apply,
    exampleThreePointTwelveProbs, Fintype.card_fin]; fin_cases i <;> norm_num
/-- Affine parameterization `i ↦ canonDual ℝ exampleThreePointTwelveFrame i + h` of dual frames. -/
def exampleThreePointTwelveDualParam (h : EuclideanSpace ℝ (Fin 3)) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ canonDual ℝ exampleThreePointTwelveFrame i + h
/-- Orthogonal involution `J(x₀, x₁, x₂) = (x₁, x₀, -x₂)` on `EuclideanSpace ℝ (Fin 3)`. -/
def exampleThreePointTwelveSymOp : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 0, -x 2]
    invFun := fun x ↦ WithLp.toLp 2 ![x 1, x 0, -x 2]
    map_add' := fun x y ↦ by ext k; (fin_cases k <;> simp); ring
    map_smul' := fun r x ↦ by ext k; fin_cases k <;> simp
    left_inv := fun x ↦ by ext k; fin_cases k <;> simp
    right_inv := fun x ↦ by ext k; fin_cases k <;> simp
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [norm_sq_finThree, norm_sq_finThree]; simp; ring) }
/-- Unique optimal perturbation coordinate `a₀ = (83 - √4142) / 268`. -/
def exampleThreePointTwelveOptCoord : ℝ := (83 - Real.sqrt 4142) / 268
/-- Unique `1`-erasure probabilistic optimal dual frame `G(a₀, a₀, 0)` of
`exampleThreePointTwelveFrame`. -/
def exampleThreePointTwelveOptDual : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  exampleThreePointTwelveDualParam
    (WithLp.toLp 2 ![exampleThreePointTwelveOptCoord, exampleThreePointTwelveOptCoord, 0])
/-- `exampleThreePointTwelveFrame` is a finite frame on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFrame_exampleThreePointTwelve : IsFrame ℝ exampleThreePointTwelveFrame := by
  refine HasBounds.isFrame (A := 1 / 7) (B := 14) ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have hsum : ∑ i : Fin 4, ‖⟪exampleThreePointTwelveFrame i, x⟫_ℝ‖ ^ 2 =
      6 * x 0 ^ 2 - 8 * x 0 * x 1 + 6 * x 1 ^ 2 - 6 * x 0 * x 2 + 6 * x 1 * x 2 + 2 * x 2 ^ 2 := by
    rw [Fin.sum_univ_four, exampleThreePointTwelveFrame]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]; ring
  rw [hsum, norm_sq_finThree]
  have hlo : 6 * x 0 ^ 2 - 8 * x 0 * x 1 + 6 * x 1 ^ 2 - 6 * x 0 * x 2 + 6 * x 1 * x 2 +
      2 * x 2 ^ 2 - 1 / 7 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
      13 / 14 * (x 0 + x 1) ^ 2 + 15 / 182 * (x 0 - x 1) ^ 2 +
        1 / 91 * (21 * (x 0 - x 1) - 13 * x 2) ^ 2 := by ring
  have hhi : 14 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
      (6 * x 0 ^ 2 - 8 * x 0 * x 1 + 6 * x 1 ^ 2 - 6 * x 0 * x 2 + 6 * x 1 * x 2 + 2 * x 2 ^ 2) =
      6 * (x 0 + x 1) ^ 2 + 1 / 2 * (2 * (x 0 - x 1) + 3 * x 2) ^ 2 + 15 / 2 * x 2 ^ 2 := by ring
  have hlo_nn : 0 ≤ 13 / 14 * (x 0 + x 1) ^ 2 + 15 / 182 * (x 0 - x 1) ^ 2 +
      1 / 91 * (21 * (x 0 - x 1) - 13 * x 2) ^ 2 := by positivity
  have hhi_nn : 0 ≤ 6 * (x 0 + x 1) ^ 2 + 1 / 2 * (2 * (x 0 - x 1) + 3 * x 2) ^ 2 +
      15 / 2 * x 2 ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩
/-- `exampleThreePointTwelveProbs` is a probabilistic erasure distribution on `Fin 4`. -/
theorem isProbErasureDist_exampleThreePointTwelve :
    IsProbErasureDist exampleThreePointTwelveProbs := by
  rw [isProbErasureDist_iff, Fin.sum_univ_four, exampleThreePointTwelveProbs]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
/-- `exampleThreePointTwelveWeights` is a weight number sequence for dimension `3`. -/
theorem isWeightSeq_exampleThreePointTwelve : IsWeightSeq 3 exampleThreePointTwelveWeights :=
  isProbErasureDist_exampleThreePointTwelve.isWeightSeq_probWeightSeq (by decide)
/-- Explicit canonical dual of `exampleThreePointTwelveFrame`. -/
theorem canonDual_exampleThreePointTwelve :
    canonDual ℝ exampleThreePointTwelveFrame =
      ![WithLp.toLp 2 ![3 / 4, -1 / 4, 3 / 2], WithLp.toLp 2 ![-1 / 4, 3 / 4, -3 / 2],
        WithLp.toLp 2 ![-1 / 4, -1 / 4, 1 / 2], WithLp.toLp 2 ![-1 / 4, -1 / 4, -1 / 2]] := by
  set g : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![3 / 4, -1 / 4, 3 / 2], WithLp.toLp 2 ![-1 / 4, 3 / 4, -3 / 2],
      WithLp.toLp 2 ![-1 / 4, -1 / 4, 1 / 2], WithLp.toLp 2 ![-1 / 4, -1 / 4, -1 / 2]]
  have hSg : ∀ i : Fin 4, TauCeti.frameOperator ℝ exampleThreePointTwelveFrame (g i) =
      exampleThreePointTwelveFrame i := fun i ↦ by
    ext k; rw [TauCeti.frameOperator_apply, Fin.sum_univ_four, exampleThreePointTwelveFrame]
    (fin_cases i <;> fin_cases k <;>
      simp [g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]) <;>
      norm_num
  funext i; rw [canonDual_apply, ← hSg i]
  exact LinearMap.congr_fun (inverse_comp_frameOperator isFrame_exampleThreePointTwelve) (g i)
/-- Every dual frame of `exampleThreePointTwelveFrame` has the form `i ↦ canonDual ℝ F i + h`. -/
theorem isDualFrame_exampleThreePointTwelve_iff {G : Fin 4 → EuclideanSpace ℝ (Fin 3)} :
    IsDualFrame ℝ exampleThreePointTwelveFrame G ↔
      ∃ h : EuclideanSpace ℝ (Fin 3), G = exampleThreePointTwelveDualParam h := by
  rw [isDualFrame_iff_exists_perturbation isFrame_exampleThreePointTwelve]
  refine ⟨fun ⟨u, hGu, hu⟩ ↦ ⟨u 3, ?_⟩, ?_⟩
  · have he0 := hu (WithLp.toLp 2 ![1, 0, 0]); have he1 := hu (WithLp.toLp 2 ![0, 1, 0])
    have he2 := hu (WithLp.toLp 2 ![0, 0, 1])
    simp only [Fin.sum_univ_four, exampleThreePointTwelveFrame,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
      at he0 he1 he2
    have hu_eq : ∀ i : Fin 4, u i = u 3 := fun i ↦ by
      ext k
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) he0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) he1
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) he2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1 h2
      (fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linarith
    funext i; rw [hGu i, exampleThreePointTwelveDualParam, hu_eq i]
  · rintro ⟨h, rfl⟩; refine ⟨fun _ ↦ h, fun _ ↦ rfl, fun x ↦ ?_⟩
    have hsum0 : ∑ i : Fin 4, exampleThreePointTwelveFrame i = 0 := by
      ext k; rw [Fin.sum_univ_four, exampleThreePointTwelveFrame]
      (fin_cases k <;> simp) <;> norm_num
    rw [← Finset.sum_smul, ← sum_inner, hsum0, inner_zero_left, zero_smul]
/-- Invariance `Φ(J h) = Φ(h)` of the `1`-erasure error under `exampleThreePointTwelveSymOp`. -/
theorem probErasureError_one_symOp_exampleThreePointTwelve (h : EuclideanSpace ℝ (Fin 3)) :
    probErasureError ℝ exampleThreePointTwelveFrame
      (exampleThreePointTwelveDualParam (exampleThreePointTwelveSymOp h))
        exampleThreePointTwelveWeights 1 =
      probErasureError ℝ exampleThreePointTwelveFrame
        (exampleThreePointTwelveDualParam h) exampleThreePointTwelveWeights 1 := by
  set F := exampleThreePointTwelveFrame; set q := exampleThreePointTwelveWeights
  set P := exampleThreePointTwelveDualParam; set J := exampleThreePointTwelveSymOp
  set σ : Fin 4 ≃ Fin 4 :=
    { toFun := ![1, 0, 3, 2]
      invFun := ![1, 0, 3, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcanon_J : ∀ i : Fin 4, J (canonDual ℝ F i) = canonDual ℝ F (σ i) := fun i ↦ by
    ext k; dsimp only [F]; rw [canonDual_exampleThreePointTwelve]
    (fin_cases i <;> fin_cases k <;> simp [J, exampleThreePointTwelveSymOp, σ]) <;> norm_num
  have hterm : ∀ i : Fin 4, q (σ i) * ‖F (σ i)‖ * ‖P (J h) (σ i)‖ = q i * ‖F i‖ * ‖P h i‖ :=
    fun i ↦ by
      have hnorm_F : ‖F (σ i)‖ = ‖F i‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        (fin_cases i <;> (rw [norm_sq_finThree, norm_sq_finThree]; simp [F, σ,
          exampleThreePointTwelveFrame])) <;> norm_num)
      have hnorm_G : ‖P (J h) (σ i)‖ = ‖P h i‖ := by
        dsimp only [P, exampleThreePointTwelveDualParam]; rw [← hcanon_J i, ← map_add J, J.norm_map]
      rw [hnorm_F, hnorm_G]; dsimp only [q]; rw [exampleThreePointTwelveWeights_eq]
      fin_cases i <;> simp [σ]
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (isWeightSeq_exampleThreePointTwelve.pos i).le
  rw [probErasureError_one_eq_sup' _ _ hq0, probErasureError_one_eq_sup' _ _ hq0]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · obtain ⟨i, rfl⟩ := σ.surjective j; rw [hterm i]
    exact Finset.le_sup' (fun k ↦ q k * ‖F k‖ * ‖P h k‖) (Finset.mem_univ i)
  · rw [← hterm i]
    exact Finset.le_sup' (fun k ↦ q k * ‖F k‖ * ‖P (J h) k‖) (Finset.mem_univ (σ i))
/-- Symmetrization inequality `Φ((1 / 2) • (h + J h)) ≤ Φ(h)` for `exampleThreePointTwelveFrame`. -/
theorem probErasureError_one_symmetrize_le_exampleThreePointTwelve
    (h : EuclideanSpace ℝ (Fin 3)) :
    probErasureError ℝ exampleThreePointTwelveFrame
      (exampleThreePointTwelveDualParam ((1 / 2 : ℝ) • (h + exampleThreePointTwelveSymOp h)))
        exampleThreePointTwelveWeights 1 ≤
      probErasureError ℝ exampleThreePointTwelveFrame
        (exampleThreePointTwelveDualParam h) exampleThreePointTwelveWeights 1 := by
  set P := exampleThreePointTwelveDualParam; set J := exampleThreePointTwelveSymOp
  have hmid : P ((1 / 2 : ℝ) • (h + J h)) = (1 / 2 : ℝ) • P h + (1 / 2 : ℝ) • P (J h) := by
    funext i; ext k; simp [P, exampleThreePointTwelveDualParam]; ring
  rw [hmid]
  have hcvx := (convexOn_probErasureError (𝕜 := ℝ) exampleThreePointTwelveFrame
    exampleThreePointTwelveWeights (by simp : 1 ≤ Fintype.card (Fin 4))).2
    (Set.mem_univ (P h)) (Set.mem_univ (P (J h)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hcvx
  exact hcvx.trans_eq (by rw [probErasureError_one_symOp_exampleThreePointTwelve]; ring)
/-- Explicit `1`-erasure error formula along the symmetric line `h = (a, a, 0)`. -/
theorem probErasureError_one_diag_exampleThreePointTwelve (a : ℝ) :
    probErasureError ℝ exampleThreePointTwelveFrame
      (exampleThreePointTwelveDualParam (WithLp.toLp 2 ![a, a, 0]))
        exampleThreePointTwelveWeights 1 =
      max ((6 / 5 : ℝ) * Real.sqrt (2 * a ^ 2 + a + 23 / 8))
        ((3 / 2 : ℝ) * Real.sqrt (12 * a ^ 2 - 6 * a + 9 / 4)) := by
  set F := exampleThreePointTwelveFrame; set q := exampleThreePointTwelveWeights
  set P := exampleThreePointTwelveDualParam
  set ha : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, a, 0]
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (isWeightSeq_exampleThreePointTwelve.pos i).le
  have hp1 : 0 ≤ 2 * a ^ 2 + a + 23 / 8 := by nlinarith [sq_nonneg (2 * a + 1 / 2)]
  have hp2 : 0 ≤ 12 * a ^ 2 - 6 * a + 9 / 4 := by nlinarith [sq_nonneg (2 * a - 1 / 2)]
  have ht : ∀ i : Fin 4, q i * ‖F i‖ * ‖P ha i‖ =
      if i = 0 ∨ i = 1 then (6 / 5 : ℝ) * Real.sqrt (2 * a ^ 2 + a + 23 / 8)
      else (3 / 2 : ℝ) * Real.sqrt (12 * a ^ 2 - 6 * a + 9 / 4) := fun i ↦ by
    refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (hq0 i) (norm_nonneg _)) (norm_nonneg _)) ?_).mp ?_
    · split_ifs <;> positivity
    · fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
         dsimp only [q, F, P]
         rw [mul_pow, mul_pow, norm_sq_finThree, norm_sq_finThree,
           exampleThreePointTwelveDualParam, canonDual_exampleThreePointTwelve,
           exampleThreePointTwelveWeights_eq, exampleThreePointTwelveFrame]
         simp [ha, mul_pow, Real.sq_sqrt hp1, Real.sq_sqrt hp2]; ring)
  rw [probErasureError_one_eq_sup' _ _ hq0]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · rw [ht i]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have h0 : q 0 * ‖F 0‖ * ‖P ha 0‖ = (6 / 5 : ℝ) * Real.sqrt (2 * a ^ 2 + a + 23 / 8) := by
      simpa using ht 0
    rw [← h0]; exact Finset.le_sup' (fun k ↦ q k * ‖F k‖ * ‖P ha k‖) (Finset.mem_univ 0)
  · have h2 : q 2 * ‖F 2‖ * ‖P ha 2‖ = (3 / 2 : ℝ) * Real.sqrt (12 * a ^ 2 - 6 * a + 9 / 4) := by
      simpa using ht 2
    rw [← h2]; exact Finset.le_sup' (fun k ↦ q k * ‖F k‖ * ‖P ha k‖) (Finset.mem_univ 2)
/-- For the canonical dual of `exampleThreePointTwelveFrame`, the `1`-erasure error equals `9 / 4`.
-/
theorem probErasureError_one_canonDual_exampleThreePointTwelve :
    probErasureError ℝ exampleThreePointTwelveFrame
      (canonDual ℝ exampleThreePointTwelveFrame) exampleThreePointTwelveWeights 1 = 9 / 4 := by
  have h0 : canonDual ℝ exampleThreePointTwelveFrame =
      exampleThreePointTwelveDualParam (WithLp.toLp 2 ![0, 0, 0]) := by
    funext i; ext k; fin_cases k <;> simp [exampleThreePointTwelveDualParam]
  rw [h0, probErasureError_one_diag_exampleThreePointTwelve 0]
  have hs2 : (3 / 2 : ℝ) * Real.sqrt (12 * 0 ^ 2 - 6 * 0 + 9 / 4) = 9 / 4 := by
    rw [show (12 * (0 : ℝ) ^ 2 - 6 * 0 + 9 / 4) = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hs1 : (6 / 5 : ℝ) * Real.sqrt (2 * 0 ^ 2 + 0 + 23 / 8) ≤ 9 / 4 := by
    have hsq : ((6 / 5 : ℝ) * Real.sqrt (2 * 0 ^ 2 + 0 + 23 / 8)) ^ 2 ≤ (9 / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 * 0 ^ 2 + 0 + 23 / 8)]
  rw [hs2, max_eq_right hs1]
private theorem optCoord_bounds_and_quadratic :
    0 < exampleThreePointTwelveOptCoord ∧ exampleThreePointTwelveOptCoord < 1 / 4 ∧
      (36 / 25 : ℝ) * (2 * exampleThreePointTwelveOptCoord ^ 2 +
        exampleThreePointTwelveOptCoord + 23 / 8) =
        (9 / 4 : ℝ) * (12 * exampleThreePointTwelveOptCoord ^ 2 -
          6 * exampleThreePointTwelveOptCoord + 9 / 4) := by
  have hgt : (64 : ℝ) < Real.sqrt 4142 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlt : Real.sqrt 4142 < 65 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [exampleThreePointTwelveOptCoord]; refine ⟨by linarith, by linarith, ?_⟩
  have hsq : (Real.sqrt 4142) ^ 2 = 4142 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq]; ring
private theorem f1_eq_f2_optCoord :
    (6 / 5 : ℝ) * Real.sqrt (2 * exampleThreePointTwelveOptCoord ^ 2 +
      exampleThreePointTwelveOptCoord + 23 / 8) =
      (3 / 2 : ℝ) * Real.sqrt (12 * exampleThreePointTwelveOptCoord ^ 2 -
        6 * exampleThreePointTwelveOptCoord + 9 / 4) := by
  obtain ⟨_, _, ha_eq⟩ := optCoord_bounds_and_quadratic
  set a₀ := exampleThreePointTwelveOptCoord
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg (2 * a₀ + 1 / 2)]),
    Real.sq_sqrt (by nlinarith [sq_nonneg (2 * a₀ - 1 / 2)])]; linear_combination ha_eq
/-- `exampleThreePointTwelveOptDual` beats `canonDual` in `1`-erasure error (`< 9 / 4`). -/
theorem probErasureError_one_exampleThreePointTwelveOptDual_lt :
    probErasureError ℝ exampleThreePointTwelveFrame exampleThreePointTwelveOptDual
      exampleThreePointTwelveWeights 1 <
        probErasureError ℝ exampleThreePointTwelveFrame
          (canonDual ℝ exampleThreePointTwelveFrame) exampleThreePointTwelveWeights 1 := by
  obtain ⟨ha_pos, ha_lt, _⟩ := optCoord_bounds_and_quadratic
  rw [probErasureError_one_canonDual_exampleThreePointTwelve, exampleThreePointTwelveOptDual,
    probErasureError_one_diag_exampleThreePointTwelve, f1_eq_f2_optCoord, max_self]
  set a₀ := exampleThreePointTwelveOptCoord
  linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)).mpr
    (by nlinarith : 12 * a₀ ^ 2 - 6 * a₀ + 9 / 4 < (3 / 2) ^ 2)]
/-- The canonical dual of `exampleThreePointTwelveFrame` is not `1`-erasure optimal. -/
theorem not_isProbOptDual_one_canonDual_exampleThreePointTwelve :
    ¬ IsProbOptDual ℝ exampleThreePointTwelveFrame exampleThreePointTwelveWeights 1
      (canonDual ℝ exampleThreePointTwelveFrame) := fun hopt ↦
  lt_irrefl _ (((isProbOptDual_one_iff.mp hopt).2 _
    (isDualFrame_exampleThreePointTwelve_iff.mpr ⟨_, rfl⟩)).trans_lt
      probErasureError_one_exampleThreePointTwelveOptDual_lt)
private theorem key_ineq_exampleThreePointTwelve :
    ∃ C₁ > 0, ∃ C₃ > 0, ∀ h : EuclideanSpace ℝ (Fin 3),
      C₁ * ((h 0 + h 1) / 2 - exampleThreePointTwelveOptCoord) ^ 2 +
        (972 / 25 : ℝ) * (2 * ((h 0 - h 1) / 2) ^ 2 + h 2 ^ 2) ≤
        C₃ * (probErasureError ℝ exampleThreePointTwelveFrame
          (exampleThreePointTwelveDualParam h) exampleThreePointTwelveWeights 1 ^ 2 -
            (36 / 25 : ℝ) * (2 * exampleThreePointTwelveOptCoord ^ 2 +
              exampleThreePointTwelveOptCoord + 23 / 8)) := by
  obtain ⟨ha_pos, ha_lt, ha_eq⟩ := optCoord_bounds_and_quadratic
  set F := exampleThreePointTwelveFrame; set q := exampleThreePointTwelveWeights
  set P := exampleThreePointTwelveDualParam
  set a₀ := exampleThreePointTwelveOptCoord; set V₀ := (36 / 25 : ℝ) * (2 * a₀ ^ 2 + a₀ + 23 / 8)
  set L₁ := (36 / 25 : ℝ) * (4 * a₀ + 1); set L₂ := (27 / 2 : ℝ) * (1 - 4 * a₀)
  have hL₁_pos : 0 < L₁ := by dsimp [L₁]; linarith
  have hL₂_pos : 0 < L₂ := by dsimp [L₂]; linarith
  refine ⟨(72 / 25 : ℝ) * L₂ + 27 * L₁, by positivity, L₂ + L₁, by positivity, fun h ↦ ?_⟩
  set s := (h 0 + h 1) / 2; set d := (h 0 - h 1) / 2; set c := h 2
  have hq_le : ∀ i : Fin 4, (q i * ‖F i‖ * ‖P h i‖) ^ 2 ≤ probErasureError ℝ F (P h) q 1 ^ 2 :=
    fun i ↦ pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (isWeightSeq_exampleThreePointTwelve.pos i).le (norm_nonneg _))
        (norm_nonneg _))
      (le_probErasureError_one _ _ (isWeightSeq_exampleThreePointTwelve.pos i).le) 2
  have hA01 : ((q 0 * ‖F 0‖ * ‖P h 0‖) ^ 2 + (q 1 * ‖F 1‖ * ‖P h 1‖) ^ 2) / 2 =
      (36 / 25 : ℝ) * (2 * s ^ 2 + s + 23 / 8 + 2 * d ^ 2 + c ^ 2) := by
    dsimp [q, F, P]
    rw [exampleThreePointTwelveDualParam, exampleThreePointTwelveDualParam,
      canonDual_exampleThreePointTwelve, exampleThreePointTwelveWeights_eq,
      exampleThreePointTwelveFrame]
    simp only [mul_pow, norm_sq_finThree, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.add_apply]; dsimp [s, d, c]; ring
  have hA23 : ((q 2 * ‖F 2‖ * ‖P h 2‖) ^ 2 + (q 3 * ‖F 3‖ * ‖P h 3‖) ^ 2) / 2 =
      (9 / 4 : ℝ) * (12 * s ^ 2 - 6 * s + 9 / 4) + (27 / 2 : ℝ) * (2 * d ^ 2 + c ^ 2) := by
    dsimp [q, F, P]
    rw [exampleThreePointTwelveDualParam, exampleThreePointTwelveDualParam,
      canonDual_exampleThreePointTwelve, exampleThreePointTwelveWeights_eq,
      exampleThreePointTwelveFrame]
    simp only [mul_pow, norm_sq_finThree, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.add_apply]; dsimp [s, d, c]; ring
  have hpoly : L₂ * ((36 / 25 : ℝ) * (2 * s ^ 2 + s + 23 / 8 + 2 * d ^ 2 + c ^ 2) - V₀) +
      L₁ * ((9 / 4 : ℝ) * (12 * s ^ 2 - 6 * s + 9 / 4) +
        (27 / 2 : ℝ) * (2 * d ^ 2 + c ^ 2) - V₀) =
      ((72 / 25 : ℝ) * L₂ + 27 * L₁) * (s - a₀) ^ 2 + (972 / 25 : ℝ) * (2 * d ^ 2 + c ^ 2) := by
    have hV₀_eq : V₀ = (9 / 4 : ℝ) * (12 * a₀ ^ 2 - 6 * a₀ + 9 / 4) := ha_eq
    have h1 : L₂ * ((36 / 25 : ℝ) * (2 * s ^ 2 + s + 23 / 8) -
          (36 / 25 : ℝ) * (2 * a₀ ^ 2 + a₀ + 23 / 8)) +
        L₁ * ((9 / 4 : ℝ) * (12 * s ^ 2 - 6 * s + 9 / 4) -
          (9 / 4 : ℝ) * (12 * a₀ ^ 2 - 6 * a₀ + 9 / 4)) =
        ((72 / 25 : ℝ) * L₂ + 27 * L₁) * (s - a₀) ^ 2 := by dsimp [L₁, L₂]; ring
    have h2 : (36 / 25 : ℝ) * L₂ + (27 / 2 : ℝ) * L₁ = 972 / 25 := by dsimp [L₁, L₂]; ring
    linear_combination h1 - L₁ * hV₀_eq + (2 * d ^ 2 + c ^ 2) * h2
  have hle1 : (36 / 25 : ℝ) * (2 * s ^ 2 + s + 23 / 8 + 2 * d ^ 2 + c ^ 2) ≤
      probErasureError ℝ F (P h) q 1 ^ 2 := by linarith [hq_le 0, hq_le 1, hA01]
  have hle2 : (9 / 4 : ℝ) * (12 * s ^ 2 - 6 * s + 9 / 4) + (27 / 2 : ℝ) * (2 * d ^ 2 + c ^ 2) ≤
      probErasureError ℝ F (P h) q 1 ^ 2 := by linarith [hq_le 2, hq_le 3, hA23]
  linarith [mul_le_mul_of_nonneg_left hle1 hL₂_pos.le, mul_le_mul_of_nonneg_left hle2 hL₁_pos.le]
/-- `exampleThreePointTwelveOptDual` is the unique `1`-erasure probabilistic optimal dual frame of
`exampleThreePointTwelveFrame`. -/
theorem optDualSet_one_exampleThreePointTwelve :
    optDualSet ℝ exampleThreePointTwelveFrame exampleThreePointTwelveWeights 1 =
      {exampleThreePointTwelveOptDual} := by
  obtain ⟨C₁, hC₁_pos, C₃, hC₃_pos, hkey⟩ := key_ineq_exampleThreePointTwelve
  set F := exampleThreePointTwelveFrame; set q := exampleThreePointTwelveWeights
  set P := exampleThreePointTwelveDualParam
  set a₀ := exampleThreePointTwelveOptCoord; set V₀ := (36 / 25 : ℝ) * (2 * a₀ ^ 2 + a₀ + 23 / 8)
  have hopt_sq : probErasureError ℝ F exampleThreePointTwelveOptDual q 1 ^ 2 = V₀ := by
    rw [exampleThreePointTwelveOptDual, probErasureError_one_diag_exampleThreePointTwelve,
      ← f1_eq_f2_optCoord, max_self, mul_pow,
      Real.sq_sqrt (by nlinarith [sq_nonneg (2 * a₀ + 1 / 2)])]; dsimp [V₀]; ring
  have hdual_opt : IsDualFrame ℝ F exampleThreePointTwelveOptDual :=
    isDualFrame_exampleThreePointTwelve_iff.mpr ⟨_, rfl⟩
  have hmem_opt : exampleThreePointTwelveOptDual ∈ optDualSet ℝ F q 1 := by
    rw [← isProbOptDual_iff, isProbOptDual_one_iff]; refine ⟨hdual_opt, fun H hH ↦ ?_⟩
    obtain ⟨h, rfl⟩ := isDualFrame_exampleThreePointTwelve_iff.mp hH
    have hlhs : 0 ≤ C₁ * ((h 0 + h 1) / 2 - a₀) ^ 2 +
        (972 / 25 : ℝ) * (2 * ((h 0 - h 1) / 2) ^ 2 + h 2 ^ 2) := by positivity
    have hsub_nn := nonneg_of_mul_nonneg_right (hlhs.trans (hkey h)) hC₃_pos
    exact le_of_sq_le_sq (by linarith [hopt_sq]) (probErasureError_nonneg (𝕜 := ℝ) F (P h) q 1)
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hmem_opt, fun G hG ↦ ?_⟩
  rw [← isProbOptDual_iff, isProbOptDual_one_iff] at hG
  obtain ⟨h, rfl⟩ := isDualFrame_exampleThreePointTwelve_iff.mp hG.1
  have hsq_le : probErasureError ℝ F (P h) q 1 ^ 2 ≤ V₀ :=
    (pow_le_pow_left₀ (probErasureError_nonneg (𝕜 := ℝ) _ _ _ 1)
      (hG.2 exampleThreePointTwelveOptDual hdual_opt) 2).trans_eq hopt_sq
  have hlhs_np : C₁ * ((h 0 + h 1) / 2 - a₀) ^ 2 +
      (972 / 25 : ℝ) * (2 * ((h 0 - h 1) / 2) ^ 2 + h 2 ^ 2) ≤ 0 :=
    (hkey h).trans (mul_nonpos_of_nonneg_of_nonpos hC₃_pos.le (by linarith))
  have ht1_nn : 0 ≤ C₁ * ((h 0 + h 1) / 2 - a₀) ^ 2 := by positivity
  have ht2_nn : 0 ≤ (972 / 25 : ℝ) * (2 * ((h 0 - h 1) / 2) ^ 2 + h 2 ^ 2) := by positivity
  have hs0 : ((h 0 + h 1) / 2 - a₀) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hC₁_pos) (sq_nonneg _)
  have hdc_np : 2 * ((h 0 - h 1) / 2) ^ 2 + h 2 ^ 2 ≤ 0 := by linarith
  have hd_eq : (h 0 - h 1) / 2 = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg ((h 0 - h 1) / 2), sq_nonneg (h 2)])
  have hc_eq : h 2 = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg ((h 0 - h 1) / 2), sq_nonneg (h 2)])
  have hs_eq : (h 0 + h 1) / 2 = a₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hs0)
  have hh_eq : h = WithLp.toLp 2 ![a₀, a₀, 0] := by ext k; fin_cases k <;> (simp; linarith)
  rw [exampleThreePointTwelveOptDual, hh_eq]
end ExampleThreePointTwelve

end

end Papers.arxiv_2606_14002
