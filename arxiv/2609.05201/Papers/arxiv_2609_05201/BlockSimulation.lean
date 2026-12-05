module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Escudero Gutiérrez, Miquel
   Saucedo, Carlos Palazuelos, "Optimal inequalities for completely bounded polynomials and the
   limitations of quantum query algorithms", arXiv:2609.05201 (v1),
   https://arxiv.org/abs/2609.05201. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05201.BlockMultilinear
public import Papers.arxiv_2609_05201.FourierGrowth
public import Papers.arxiv_2609_05201.NonAdaptiveSimulation
public import Papers.arxiv_2609_05201.Simulation

/-!
# Block-Disjoint Quantum Query Simulation, Regime Comparison, and Circuit Witnesses

Synthesis of Section 3.1 (`BlockMultilinear`) and Section 3.2 (`Simulation`) for quantum query
algorithms querying disjoint input blocks (`BlockDisjointQQA`), proving Corollary 1.5, Remark 3.7
comparing the three adaptive and non-adaptive simulation bounds $16 t^3 / (\varepsilon^4 \delta^3)$,
$4 t^2 / (\varepsilon^2 \delta^2)$, and $t^2 / (\varepsilon^2 \delta)$, and concrete non-degenerate
quantum query circuit witnesses across all four algorithm models of `arXiv:2609.05201v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_05201.BlockDisjointQQA.sum_sqrt_coordInf_amplitude_le`,
  `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_junta_l2_amplitude`,
  `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_nonAdaptiveDet_sim`: Corollary 1.5, proving
  $\sum_{s,j} \sqrt{\mathrm{Inf}_{(s,j)}[a]} \le t$, $L^2$ junta approximation of size at most
  $t^2 / (\varepsilon^2 \delta)$, and deterministic non-adaptive classical simulation making at most
  $t^2 / (\varepsilon^2 \delta)$ queries.
- `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_dtree_simAA_amplitude`,
  `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_dtree_simInf_amplitude`,
  `Papers.arxiv_2609_05201.BlockDisjointQQA.simulation_comparison`: Remark 3.7, proving all three
  classical simulation guarantees ($16 t^3 / (\varepsilon^4 \delta^3)$ adaptive via Theorem 3.4,
  $4 t^2 / (\varepsilon^2 \delta^2)$ adaptive via Theorem 3.5, and $t^2 / (\varepsilon^2 \delta)$
  non-adaptive via Corollary 1.5) directly on `BlockDisjointQQA` amplitudes.
- `Papers.arxiv_2609_05201.blockFirstProdQQA`,
  `Papers.arxiv_2609_05201.amplitude_blockFirstProdQQA`,
  `Papers.arxiv_2609_05201.standardTwoBitQQA`,
  `Papers.arxiv_2609_05201.fourierLevelL1_two_standardTwoBitQQA`,
  `Papers.arxiv_2609_05201.boundedAdaptTwoBitQQA`,
  `Papers.arxiv_2609_05201.fourierLevelL1_two_boundedAdaptTwoBitQQA`,
  `Papers.arxiv_2609_05201.nonAdaptiveTwoBitQQA`,
  `Papers.arxiv_2609_05201.fourierL1Norm_nonAdaptiveTwoBitQQA`: concrete quantum query circuits
  realizing non-trivial higher-degree amplitudes and acceptance probabilities across all four query
  models.

## Source correspondence

- `paper.tex` (`arXiv:2609.05201v1`):
  - Corollary 1.5:
    `Papers.arxiv_2609_05201.BlockDisjointQQA.sum_sqrt_coordInf_amplitude_le`,
    `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_junta_l2_amplitude`,
    `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_nonAdaptiveDet_sim`.
  - Remark 3.7:
    `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_dtree_simAA_amplitude`,
    `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_dtree_simInf_amplitude`,
    `Papers.arxiv_2609_05201.BlockDisjointQQA.simulation_comparison`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_05201

open scoped BigOperators

/-! ### Section 1: Corollary 1.5 — Non-Adaptive Simulation of Block-Disjoint Quantum Amplitudes -/

section Corollary15

/-- Every $t$-query `BlockDisjointQQA` amplitude satisfies the root-influence bound
$\sum_{(s, j)} \sqrt{\mathrm{Inf}_{(s, j)}[a]} \le t$. -/
theorem BlockDisjointQQA.sum_sqrt_coordInf_amplitude_le {n t : ℕ} (A : BlockDisjointQQA n t) :
    (∑ q : Fin t × Fin n, Real.sqrt (BooleanFunction.coordInf q A.amplitude)) ≤ (t : ℝ) := by
  rw [Fintype.sum_prod_type]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have hdiv :=
      (A.isBlockMultilinear_amplitude.sum_sqrt_coordInf_div_le_blockCBNorm ht).trans
        A.blockCBNorm_amplitude_le_one
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    exact (div_le_iff₀ ht_pos).mp hdiv |> fun h ↦ by linarith

/-- $L^2$ junta approximation of a `BlockDisjointQQA` amplitude depending on at most
$t^2 / (\varepsilon^2 \delta)$ variables. -/
theorem BlockDisjointQQA.exists_junta_l2_amplitude {n t : ℕ} (A : BlockDisjointQQA n t)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (J : Finset (Fin t × Fin n)) (q : (Fin t × Fin n → Bool) → ℝ),
      BooleanFunction.DependsOnlyOn J q ∧
      (J.card : ℝ) ≤ (t : ℝ) ^ 2 / (ε ^ 2 * δ) ∧
      BooleanFunction.cubeExpect (fun x ↦ (q x - A.amplitude x) ^ 2) ≤ ε ^ 2 * δ := by
  obtain ⟨J, q, hdep, hcard, hl2⟩ := exists_junta_l2_of_sqrt_coordInf A.amplitude hε hδ
  refine ⟨J, q, hdep, hcard.trans ?_, hl2⟩
  have hsum_nn : 0 ≤ ∑ q₀ : Fin t × Fin n, Real.sqrt (BooleanFunction.coordInf q₀ A.amplitude) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hsum_nn A.sum_sqrt_coordInf_amplitude_le 2) (by positivity)

/-- For any $t$-query `BlockDisjointQQA` and any $\varepsilon, \delta > 0$, there exists a
deterministic non-adaptive classical query algorithm making at most $t^2 / (\varepsilon^2 \delta)$
queries that approximates `A.amplitude` within additive error $\varepsilon$ on at least a
$1 - \delta$ fraction of inputs. -/
theorem BlockDisjointQQA.exists_nonAdaptiveDet_sim {n t : ℕ} (A : BlockDisjointQQA n t)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C : NonAdaptiveDetQueryAlg (Fin t × Fin n) ℝ,
      (C.numQueries : ℝ) ≤ (t : ℝ) ^ 2 / (ε ^ 2 * δ) ∧
      1 - δ ≤ approxFraction C.eval A.amplitude ε := by
  obtain ⟨C, hq, happ⟩ := exists_nonAdaptiveDet_of_sqrt_coordInf A.amplitude hε hδ
  refine ⟨C, hq.trans ?_, happ⟩
  have hsum_nn : 0 ≤ ∑ q₀ : Fin t × Fin n, Real.sqrt (BooleanFunction.coordInf q₀ A.amplitude) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hsum_nn A.sum_sqrt_coordInf_amplitude_le 2) (by positivity)

end Corollary15

/-! ### Section 2: Subcube Restriction Closure & Remark 3.7 Simulation Comparison -/

section Remark37Comparison

private def mapDTreeVars {I J A O : Type*} (f : I → J) :
    QueryComplexity.DTree I A O → QueryComplexity.DTree J A O
  | .leaf o => .leaf o
  | .node i k => .node (f i) (fun a ↦ mapDTreeVars f (k a))

private lemma eval_mapDTreeVars {I J A O : Type*} (f : I → J)
    (T : QueryComplexity.DTree I A O) (x : J → A) :
    (mapDTreeVars f T).eval x = T.eval (x ∘ f) := by
  induction T with
  | leaf o => simp [mapDTreeVars, QueryComplexity.DTree.eval_leaf]
  | node i k ih =>
    simp [mapDTreeVars, QueryComplexity.DTree.eval_node, Function.comp_apply, ih (x (f i))]

private lemma depth_mapDTreeVars {I J A O : Type*} [Fintype A] (f : I → J)
    (T : QueryComplexity.DTree I A O) :
    (mapDTreeVars f T).depth = T.depth := by
  induction T with
  | leaf o => simp [mapDTreeVars, QueryComplexity.DTree.depth_leaf]
  | node i k ih => simp [mapDTreeVars, QueryComplexity.DTree.depth_node, ih]

private def embedAssign {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n)
    (z : Fin t × Fin n → Bool) (y : Fin m → Bool) (q : Fin t × Fin n) : Bool := by
  classical exact if h : ∃ k : Fin m, φ k = q then y (Classical.choose h) else z q

private lemma embedAssign_apply_map {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n)
    (z : Fin t × Fin n → Bool) (y : Fin m → Bool) (k : Fin m) :
    embedAssign φ z y (φ k) = y k := by
  classical
  have hex : ∃ k' : Fin m, φ k' = φ k := ⟨k, rfl⟩
  simp only [embedAssign, hex, ↓reduceDIte]
  exact congrArg y (φ.injective (Classical.choose_spec hex))

private lemma embedAssign_apply_not_mem {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n)
    (z : Fin t × Fin n → Bool) (y : Fin m → Bool) {q : Fin t × Fin n}
    (hq : ¬ ∃ k : Fin m, φ k = q) :
    embedAssign φ z y q = z q := by
  classical simp [embedAssign, hq]

private def pullbackSubcube {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n)
    (z : Fin t × Fin n → Bool) (a : (Fin t × Fin n → Bool) → ℝ) (y : Fin m → Bool) : ℝ :=
  a (embedAssign φ z y)

private lemma restrictCoord_pullbackSubcube {t n m : ℕ} (φ : Fin (m + 1) ↪ Fin t × Fin n)
    (z : Fin t × Fin n → Bool) (a : (Fin t × Fin n → Bool) → ℝ) (i : Fin (m + 1)) (b : Bool) :
    BooleanFunction.restrictCoord i b (pullbackSubcube φ z a) =
      pullbackSubcube ⟨fun k ↦ φ (i.succAbove k),
          fun _ _ h ↦ i.succAbove_right_injective (φ.injective h)⟩
        (Function.update z (φ i) b) a := by
  funext y
  rw [BooleanFunction.restrictCoord_apply]
  dsimp only [pullbackSubcube]
  congr 1; funext q
  let φ' : Fin m ↪ Fin t × Fin n :=
    ⟨fun k ↦ φ (i.succAbove k), fun _ _ h ↦ i.succAbove_right_injective (φ.injective h)⟩
  by_cases hex : ∃ k : Fin (m + 1), φ k = q
  · rcases hex with ⟨k, rfl⟩
    rw [embedAssign_apply_map]
    refine i.succAboveCases ?_ (fun k₀ ↦ ?_) k
    · rw [Fin.insertNth_apply_same]
      have hnot : ¬ ∃ k' : Fin m, φ' k' = φ i := by
        rintro ⟨k', hk'⟩; exact Fin.succAbove_ne i k' (φ.injective hk')
      rw [embedAssign_apply_not_mem φ' _ y hnot, Function.update_self]
    · rw [Fin.insertNth_apply_succAbove]
      exact (embedAssign_apply_map φ' _ y k₀).symm
  · have hnot' : ¬ ∃ k' : Fin m, φ' k' = q := fun ⟨k', hk'⟩ ↦ hex ⟨i.succAbove k', hk'⟩
    have hne : q ≠ φ i := fun hq ↦ hex ⟨i, hq.symm⟩
    rw [embedAssign_apply_not_mem φ z _ hex, embedAssign_apply_not_mem φ' _ y hnot',
      Function.update_of_ne hne]

private def freezeOutside {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n)
    (z : Fin t × Fin n → Bool) (a : (Fin t × Fin n → Bool) → ℝ)
    (x : Fin t × Fin n → Bool) : ℝ :=
  a fun q ↦ if q ∈ Finset.univ.map φ then x q else z q

private lemma freezeOutside_eq_pullbackSubcube {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n)
    (z : Fin t × Fin n → Bool) (a : (Fin t × Fin n → Bool) → ℝ) (x : Fin t × Fin n → Bool) :
    freezeOutside φ z a x = pullbackSubcube φ z a (fun k ↦ x (φ k)) := by
  dsimp only [freezeOutside, pullbackSubcube]
  congr 1; funext q
  by_cases hmem : q ∈ Finset.univ.map φ
  · rcases Finset.mem_map.mp hmem with ⟨k, _, rfl⟩
    simp [embedAssign_apply_map]
  · have hnot : ¬ ∃ k : Fin m, φ k = q := fun ⟨k, hk⟩ ↦
      hmem (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
    simp [hmem, embedAssign_apply_not_mem φ z _ hnot]

private lemma isBlockMultilinear_and_blockCBNorm_freezeOutside {t n m : ℕ}
    (φ : Fin m ↪ Fin t × Fin n) (z : Fin t × Fin n → Bool)
    {a : (Fin t × Fin n → Bool) → ℝ} (ha : IsBlockMultilinear a) :
    IsBlockMultilinear (freezeOutside φ z a) ∧
    blockCBNorm (freezeOutside φ z a) ≤ blockCBNorm a := by
  let projIdx : Fin t → Fin (n + 1) → Fin (n + 1) := fun r i ↦
    Fin.cases 0 (fun j ↦ if (r, j) ∈ Finset.univ.map φ then j.succ else 0) i
  let signFac : Fin t → Fin (n + 1) → ℝ := fun r i ↦
    Fin.cases 1 (fun j ↦ if (r, j) ∈ Finset.univ.map φ then 1
      else CommunicationComplexity.boolSign (z (r, j))) i
  have hvar : ∀ (x : Fin t × Fin n → Bool) (r : Fin t) (i : Fin (n + 1)),
      blockVarEval (fun q ↦ if q ∈ Finset.univ.map φ then x q else z q) r i =
        signFac r i * blockVarEval x r (projIdx r i) := fun x r i ↦ by
    cases i using Fin.cases with
    | zero => simp [projIdx, signFac]
    | succ j =>
      simp only [projIdx, signFac, Fin.cases_succ, blockVarEval_succ]
      split_ifs with hmem <;> simp
  let c : (Fin t → Fin (n + 1)) → ℝ := fun idx' ↦
    ∑ idx ∈ Finset.univ.filter (fun idx : Fin t → Fin (n + 1) ↦
        (fun r ↦ projIdx r (idx r)) = idx'),
      blockCoeff a idx * ∏ r : Fin t, signFac r (idx r)
  have hexp : ∀ x : Fin t × Fin n → Bool,
      freezeOutside φ z a x =
        ∑ idx' : Fin t → Fin (n + 1), c idx' * ∏ r : Fin t, blockVarEval x r (idx' r) := by
    intro x
    change a (fun q ↦ if q ∈ Finset.univ.map φ then x q else z q) = _
    rw [ha.eval_eq_sum]
    simp_rw [hvar, Finset.prod_mul_distrib, ← mul_assoc]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun idx : Fin t → Fin (n + 1) ↦ fun r ↦ projIdx r (idx r))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun idx' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    congr 1
    exact Finset.prod_congr rfl fun r _ ↦ by rw [congrFun (Finset.mem_filter.mp hidx).2 r]
  obtain ⟨hbm, hcoeff⟩ := isBlockMultilinear_and_blockCoeff_of_eq_sum hexp
  refine ⟨hbm, ?_⟩
  rw [blockCBNorm_le_iff]
  intro k X hX hid
  let Y : Fin t → Fin (n + 1) → (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    fun r i ↦ signFac r i • X r (projIdx r i)
  have hY : ∀ r i, ‖Y r i‖ ≤ 1 := fun r i ↦ by
    have habs : |signFac r i| = 1 := by
      cases i using Fin.cases with
      | zero => simp [signFac]
      | succ j =>
        simp only [signFac, Fin.cases_succ]
        split_ifs <;> [exact abs_one; exact CommunicationComplexity.abs_boolSign _]
    rw [norm_smul, Real.norm_eq_abs, habs, one_mul]
    exact hX r (projIdx r i)
  have hYid : ∀ r, Y r 0 = ContinuousLinearMap.id ℝ _ := fun r ↦ by
    simp [Y, signFac, projIdx, hid r]
  have hclm_smul : ∀ {M : ℕ} (αs : Fin M → ℝ)
      (Fs : Fin M → (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))),
      clmFinProd (fun r ↦ αs r • Fs r) = (∏ r : Fin M, αs r) • clmFinProd Fs := by
    intro M
    induction M with
    | zero => intro _ _; ext v; simp
    | succ M ih =>
      intro αs Fs
      rw [clmFinProd_succ, clmFinProd_succ, Fin.prod_univ_succ]
      have htail : (Fin.tail fun r : Fin (M + 1) ↦ αs r • Fs r) =
          fun r : Fin M ↦ Fin.tail αs r • Fin.tail Fs r := rfl
      rw [htail, ih]
      ext v i
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        PiLp.smul_apply, smul_eq_mul, Fin.tail]
      ring
  have heval : blockOpEval (freezeOutside φ z a) X = blockOpEval a Y := by
    rw [blockOpEval_def, blockOpEval_def]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun idx : Fin t → Fin (n + 1) ↦ fun r ↦ projIdx r (idx r))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun idx' _ ↦ ?_
    rw [hcoeff idx', Finset.sum_smul]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    have heq := (Finset.mem_filter.mp hidx).2
    have hprod : clmFinProd (fun r ↦ Y r (idx r)) =
        (∏ r : Fin t, signFac r (idx r)) • clmFinProd (fun r ↦ X r (idx' r)) := by
      dsimp only [Y]
      rw [hclm_smul]
      congr 2; funext r; rw [congrFun heq r]
    rw [hprod, smul_smul]
  rw [heval]
  exact norm_blockOpEval_le_blockCBNorm a hY hYid

private lemma univ_boolCube_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (@Finset.univ (ι → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (ι → Bool) Pi.instFintype) := by
  ext x; simp [@Finset.mem_univ _ Pi.instFintype]

private def splitCubeEquiv {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n) :
    (Fin t × Fin n → Bool) ≃
      ((Fin m → Bool) × ({q : Fin t × Fin n // q ∉ Finset.univ.map φ} → Bool)) where
  toFun x := (fun k ↦ x (φ k), fun q ↦ x q.1)
  invFun p q :=
    if h : q ∈ Finset.univ.map φ then p.1 (Classical.choose (Finset.mem_map.mp h)) else p.2 ⟨q, h⟩
  left_inv x := by
    funext q
    dsimp only
    split_ifs with h
    · exact congrArg x (Classical.choose_spec (Finset.mem_map.mp h)).2
    · rfl
  right_inv := fun ⟨y, w⟩ ↦ by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun ⟨q, hq⟩ ↦ by simp [hq])
    have hmem : φ k ∈ Finset.univ.map φ := Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    simp only [hmem, ↓reduceDIte]
    exact congrArg y (φ.injective (Classical.choose_spec (Finset.mem_map.mp hmem)).2)

private lemma cubeExpect_comp_proj {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n)
    (g : (Fin m → Bool) → ℝ) :
    BooleanFunction.cubeExpect (fun x : Fin t × Fin n → Bool ↦ g (fun k ↦ x (φ k))) =
      BooleanFunction.cubeExpect g := by
  have hcard : Fintype.card {q : Fin t × Fin n // q ∉ Finset.univ.map φ} + m = t * n := by
    have hcompl : Fintype.card {q : Fin t × Fin n // q ∉ Finset.univ.map φ} =
        ((Finset.univ : Finset (Fin t × Fin n)) \ Finset.univ.map φ).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun q ↦ ⟨q.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, q.2⟩⟩
          invFun := fun q ↦ ⟨q.1, (Finset.mem_sdiff.mp q.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hsub : Finset.univ.map φ ⊆ (Finset.univ : Finset (Fin t × Fin n)) := Finset.subset_univ _
    have hm : (Finset.univ.map φ).card = m := by simp
    have htot := Finset.card_sdiff_add_card_eq_card hsub
    rw [← hcompl, hm, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at htot
    exact htot
  rw [BooleanFunction.cubeExpect_def, BooleanFunction.cubeExpect_def, univ_boolCube_eq_pi,
    univ_boolCube_eq_pi]
  have hsum : (∑ x : Fin t × Fin n → Bool, g (fun k ↦ x (φ k))) =
      (2 : ℝ) ^ Fintype.card {q : Fin t × Fin n // q ∉ Finset.univ.map φ} *
        ∑ y : Fin m → Bool, g y := by
    rw [← (splitCubeEquiv φ).symm.sum_comp
      (fun x : Fin t × Fin n → Bool ↦ g (fun k ↦ x (φ k))), Fintype.sum_prod_type]
    have hinner : ∀ (y : Fin m → Bool)
        (w : {q : Fin t × Fin n // q ∉ Finset.univ.map φ} → Bool),
        (fun k ↦ (splitCubeEquiv φ).symm (y, w) (φ k)) = y := fun y w ↦
      congrArg Prod.fst ((splitCubeEquiv φ).right_inv (y, w))
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]; push_cast; rfl
  rw [hsum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← hcard,
    pow_add]
  have hpow_ne : (2 : ℝ) ^ Fintype.card {q : Fin t × Fin n // q ∉ Finset.univ.map φ} ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  field_simp

private lemma pullbackSubcube_stats {t n m : ℕ} (φ : Fin m ↪ Fin t × Fin n)
    (z : Fin t × Fin n → Bool) (a : (Fin t × Fin n → Bool) → ℝ) :
    let q := pullbackSubcube φ z a
    let a' := freezeOutside φ z a
    BooleanFunction.cubeVar q = BooleanFunction.cubeVar a' ∧
    BooleanFunction.totalInf q = BooleanFunction.totalInf a' ∧
    BooleanFunction.maxCoordInf q = BooleanFunction.maxCoordInf a' ∧
    (IsBlockMultilinear a' → fourierDeg q ≤ t) := by
  intro q a'
  have heq : ∀ x : Fin t × Fin n → Bool, a' x = q (fun k ↦ x (φ k)) :=
    freezeOutside_eq_pullbackSubcube φ z a
  have hexp1 : BooleanFunction.cubeExpect a' = BooleanFunction.cubeExpect q := by
    have h1 : a' = fun x ↦ q (fun k ↦ x (φ k)) := funext heq
    rw [h1]; exact cubeExpect_comp_proj φ q
  have hexp2 : BooleanFunction.cubeExpect (fun x ↦ a' x ^ 2) =
      BooleanFunction.cubeExpect (fun y ↦ q y ^ 2) := by
    have h2 : (fun x ↦ a' x ^ 2) = fun x ↦ (fun y ↦ q y ^ 2) (fun k ↦ x (φ k)) :=
      funext fun x ↦ by rw [heq]
    rw [h2]; exact cubeExpect_comp_proj φ (fun y ↦ q y ^ 2)
  have hvar : BooleanFunction.cubeVar q = BooleanFunction.cubeVar a' := by
    rw [BooleanFunction.cubeVar_eq_sub, BooleanFunction.cubeVar_eq_sub, hexp1, hexp2]
  have hcoord_in : ∀ k : Fin m,
      BooleanFunction.coordInf (φ k) a' = BooleanFunction.coordInf k q := fun k ↦ by
    rw [BooleanFunction.coordInf_def, BooleanFunction.coordInf_def]
    have hdiff : (fun x : Fin t × Fin n → Bool ↦ BooleanFunction.coordDiff (φ k) a' x ^ 2) =
        fun x ↦ (fun y : Fin m → Bool ↦ BooleanFunction.coordDiff k q y ^ 2)
          (fun k' ↦ x (φ k')) := by
      funext x
      dsimp only
      rw [BooleanFunction.coordDiff_apply, BooleanFunction.coordDiff_apply, heq, heq]
      have hupd : ∀ b : Bool,
          (fun k' : Fin m ↦ Function.update x (φ k) b (φ k')) =
            Function.update (fun k' : Fin m ↦ x (φ k')) k b := fun b ↦ by
        funext k'
        by_cases hk : k' = k
        · subst hk; simp
        · simp [hk, φ.injective.ne hk]
      rw [hupd false, hupd true]
    rw [hdiff]; exact cubeExpect_comp_proj φ (fun y ↦ BooleanFunction.coordDiff k q y ^ 2)
  have hcoord_out : ∀ q₀ : Fin t × Fin n, q₀ ∉ Finset.univ.map φ →
      BooleanFunction.coordInf q₀ a' = 0 := fun q₀ hnot ↦ by
    rw [BooleanFunction.coordInf_def]
    have hzero : (fun x : Fin t × Fin n → Bool ↦ BooleanFunction.coordDiff q₀ a' x ^ 2) =
        fun _ ↦ 0 := by
      funext x
      rw [BooleanFunction.coordDiff_apply, heq, heq]
      have hupd : ∀ b : Bool, (fun k' : Fin m ↦ Function.update x q₀ b (φ k')) =
          fun k' : Fin m ↦ x (φ k') := fun b ↦ by
        funext k'
        have hne : φ k' ≠ q₀ := fun h ↦ hnot (Finset.mem_map.mpr ⟨k', Finset.mem_univ k', h⟩)
        simp [hne]
      rw [hupd false, hupd true]; ring
    rw [hzero, BooleanFunction.cubeExpect_const]
  have htot : BooleanFunction.totalInf q = BooleanFunction.totalInf a' := by
    rw [BooleanFunction.totalInf_def, BooleanFunction.totalInf_def,
      ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map φ))]
    have hsdiff : ∑ q₀ ∈ (Finset.univ : Finset (Fin t × Fin n)) \ Finset.univ.map φ,
        BooleanFunction.coordInf q₀ a' = 0 :=
      Finset.sum_eq_zero fun q₀ hq₀ ↦ hcoord_out q₀ (Finset.mem_sdiff.mp hq₀).2
    rw [hsdiff, zero_add, Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ (hcoord_in k).symm
  have hmax : BooleanFunction.maxCoordInf q = BooleanFunction.maxCoordInf a' := by
    apply le_antisymm
    · rw [BooleanFunction.maxCoordInf_le_iff (BooleanFunction.maxCoordInf_nonneg a')]
      intro k; rw [← hcoord_in k]; exact BooleanFunction.coordInf_le_maxCoordInf (φ k) a'
    · rw [BooleanFunction.maxCoordInf_le_iff (BooleanFunction.maxCoordInf_nonneg q)]
      intro q₀
      by_cases hmem : q₀ ∈ Finset.univ.map φ
      · rcases Finset.mem_map.mp hmem with ⟨k, _, rfl⟩
        rw [hcoord_in k]; exact BooleanFunction.coordInf_le_maxCoordInf k q
      · rw [hcoord_out q₀ hmem]; exact BooleanFunction.maxCoordInf_nonneg q
  refine ⟨hvar, htot, hmax, fun hbm ↦ ?_⟩
  rw [fourierDeg_le_iff, BooleanFunction.hasFourierDegreeLE_iff]
  intro U hU
  have hfc : BooleanFunction.fourierCoeff q U = BooleanFunction.fourierCoeff a' (U.map φ) := by
    rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
      BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]
    have hfn : (fun x : Fin t × Fin n → Bool ↦ a' x * BooleanFunction.walshChar (U.map φ) x) =
        fun x ↦ (fun y : Fin m → Bool ↦ q y * BooleanFunction.walshChar U y)
          (fun k ↦ x (φ k)) := by
      funext x
      dsimp only
      rw [heq, BooleanFunction.walshChar_def, BooleanFunction.walshChar_def, Finset.prod_map]
    rw [hfn]
    exact (cubeExpect_comp_proj φ (fun y ↦ q y * BooleanFunction.walshChar U y)).symm
  rw [hfc]
  exact BooleanFunction.hasFourierDegreeLE_iff.mp hbm.hasFourierDegreeLE (U.map φ)
    (by simpa using hU)

private def blockRestrictedFamily (t n : ℕ) (m : ℕ) : Set ((Fin m → Bool) → ℝ) :=
  {q | ∃ (φ : Fin m ↪ Fin t × Fin n) (z : Fin t × Fin n → Bool)
    (a : (Fin t × Fin n → Bool) → ℝ),
    IsBlockMultilinear a ∧ blockCBNorm a ≤ 1 ∧ (∀ x, |a x| ≤ 1) ∧ q = pullbackSubcube φ z a}

private lemma isRestrictionClosed_blockRestrictedFamily (t n : ℕ) :
    BooleanFunction.IsRestrictionClosed (blockRestrictedFamily t n) := by
  rw [BooleanFunction.isRestrictionClosed_iff]
  rintro m _ ⟨φ, z, a, ha_bm, ha_cb, ha_bd, rfl⟩ i b
  exact ⟨⟨fun k ↦ φ (i.succAbove k), fun _ _ h ↦ i.succAbove_right_injective (φ.injective h)⟩,
    Function.update z (φ i) b, a, ha_bm, ha_cb, ha_bd, restrictCoord_pullbackSubcube φ z a i b⟩

private lemma approxFraction_mapDTreeVars_equiv {t n : ℕ}
    (T : QueryComplexity.DTree (Fin (t * n)) Bool ℝ) (p : (Fin t × Fin n → Bool) → ℝ) (ε : ℝ) :
    approxFraction (mapDTreeVars finProdFinEquiv.symm T).eval p ε =
      approxFraction T.eval (fun y : Fin (t * n) → Bool ↦ p (y ∘ finProdFinEquiv)) ε := by
  classical
  rw [approxFraction_def, approxFraction_def]
  let e : (Fin t × Fin n → Bool) ≃ (Fin (t * n) → Bool) :=
    Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)
  rw [BooleanFunction.cubeExpect_def, BooleanFunction.cubeExpect_def, univ_boolCube_eq_pi,
    univ_boolCube_eq_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hev : (mapDTreeVars finProdFinEquiv.symm T).eval x = T.eval (e x) :=
    eval_mapDTreeVars finProdFinEquiv.symm T x
  have hpx : p ((e x) ∘ finProdFinEquiv) = p x := by
    congr 1; funext q; simp [e]
  rw [hev, hpx]

private lemma amplitude_comp_mem_blockRestrictedFamily {n t : ℕ} (A : BlockDisjointQQA n t) :
    (fun y : Fin (t * n) → Bool ↦ A.amplitude (y ∘ finProdFinEquiv)) ∈
      blockRestrictedFamily t n (t * n) := by
  refine ⟨finProdFinEquiv.symm.toEmbedding, fun _ ↦ false, A.amplitude,
    A.isBlockMultilinear_amplitude, A.blockCBNorm_amplitude_le_one, A.abs_amplitude_le_one, ?_⟩
  funext y
  dsimp only [pullbackSubcube]
  congr 1; funext q
  have h := embedAssign_apply_map finProdFinEquiv.symm.toEmbedding (fun _ ↦ false) y
    (finProdFinEquiv q)
  simpa using h.symm

/-- For $t \ge 1$ and $\varepsilon, \delta > 0$, any $t$-query `BlockDisjointQQA` amplitude can be
$\varepsilon$-approximated on at least a $1 - \delta$ fraction of inputs by an adaptive decision
tree of depth at most $16 t^3 / (\varepsilon^4 \delta^3)$. -/
theorem BlockDisjointQQA.exists_dtree_simAA_amplitude {n t : ℕ} (ht : 1 ≤ t)
    (A : BlockDisjointQQA n t) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : QueryComplexity.DTree (Fin t × Fin n) Bool ℝ,
      (T.depth : ℝ) ≤ 16 * (t : ℝ) ^ 3 / (ε ^ 4 * δ ^ 3) ∧
      1 - δ ≤ approxFraction T.eval A.amplitude ε := by
  let p₀ : (Fin (t * n) → Bool) → ℝ := fun y ↦ A.amplitude (y ∘ finProdFinEquiv)
  let w : ℕ → ℝ → ℝ := fun _ v ↦ v ^ 2 / (t : ℝ) ^ 2
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hw_pos : 0 < w (fourierDeg p₀) (ε ^ 2 * δ / 2) := by dsimp [w]; positivity
  obtain ⟨T₀, hdepth₀, happ₀⟩ := exists_dtree_simAA (blockRestrictedFamily t n)
    (isRestrictionClosed_blockRestrictedFamily t n)
    (by rintro m _ ⟨φ, z, a, _, _, hbd, rfl⟩ y; exact hbd _)
    w (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ v₁ v₂ hv₁ hv₁₂ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hv₁ hv₁₂ 2) (sq_nonneg _))
    (by
      rintro m _ ⟨φ, z, a, ha_bm, ha_cb, _, rfl⟩
      obtain ⟨ha'_bm, ha'_cb⟩ := isBlockMultilinear_and_blockCBNorm_freezeOutside φ z ha_bm
      obtain ⟨hvar, _, hmax, _⟩ := pullbackSubcube_stats φ z a
      rw [hvar, hmax]
      exact ha'_bm.cubeVar_sq_div_le_maxCoordInf ht (ha'_cb.trans ha_cb))
    (amplitude_comp_mem_blockRestrictedFamily A) hε hδ hw_pos
  have hdeg_le : fourierDeg p₀ ≤ t := by
    obtain ⟨_, _, _, hdeg⟩ := pullbackSubcube_stats finProdFinEquiv.symm.toEmbedding
      (fun _ ↦ false) A.amplitude
    have heq : p₀ =
        pullbackSubcube finProdFinEquiv.symm.toEmbedding (fun _ ↦ false) A.amplitude := by
      funext y; dsimp only [p₀, pullbackSubcube]; congr 1; funext q
      simpa using (embedAssign_apply_map finProdFinEquiv.symm.toEmbedding (fun _ ↦ false) y
        (finProdFinEquiv q)).symm
    rw [heq]
    exact hdeg (isBlockMultilinear_and_blockCBNorm_freezeOutside _ _
      A.isBlockMultilinear_amplitude).1
  refine ⟨mapDTreeVars finProdFinEquiv.symm T₀, ?_, ?_⟩
  · rw [depth_mapDTreeVars]
    refine hdepth₀.trans ?_
    have hdeg_r : (fourierDeg p₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hdeg_le
    calc 4 * (fourierDeg p₀ : ℝ) / (δ * w (fourierDeg p₀) (ε ^ 2 * δ / 2))
        ≤ 4 * (t : ℝ) / (δ * ((ε ^ 2 * δ / 2) ^ 2 / (t : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 16 * (t : ℝ) ^ 3 / (ε ^ 4 * δ ^ 3) := by field_simp; ring
  · rwa [approxFraction_mapDTreeVars_equiv]

/-- For $t \ge 1$ and $\varepsilon, \delta > 0$, any $t$-query `BlockDisjointQQA` amplitude can be
$\varepsilon$-approximated on at least a $1 - \delta$ fraction of inputs by an adaptive decision
tree of depth at most $4 t^2 / (\varepsilon^2 \delta^2)$. -/
theorem BlockDisjointQQA.exists_dtree_simInf_amplitude {n t : ℕ} (ht : 1 ≤ t)
    (A : BlockDisjointQQA n t) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : QueryComplexity.DTree (Fin t × Fin n) Bool ℝ,
      (T.depth : ℝ) ≤ 4 * (t : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) ∧
      1 - δ ≤ approxFraction T.eval A.amplitude ε := by
  let p₀ : (Fin (t * n) → Bool) → ℝ := fun y ↦ A.amplitude (y ∘ finProdFinEquiv)
  let w : ℕ → ℝ := fun _ ↦ (t : ℝ) ^ 2
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  obtain ⟨T₀, hdepth₀, happ₀⟩ := exists_dtree_simInf (blockRestrictedFamily t n)
    (isRestrictionClosed_blockRestrictedFamily t n)
    w (fun _ _ _ ↦ le_rfl) (fun _ ↦ by dsimp [w]; positivity)
    (by
      rintro m _ ⟨φ, z, a, ha_bm, ha_cb, _, rfl⟩
      obtain ⟨ha'_bm, ha'_cb⟩ := isBlockMultilinear_and_blockCBNorm_freezeOutside φ z ha_bm
      obtain ⟨_, htot, hmax, _⟩ := pullbackSubcube_stats φ z a
      rw [htot, hmax]
      exact ha'_bm.totalInf_sq_div_le_maxCoordInf ht (ha'_cb.trans ha_cb))
    (amplitude_comp_mem_blockRestrictedFamily A) hε hδ
  refine ⟨mapDTreeVars finProdFinEquiv.symm T₀, ?_, ?_⟩
  · rw [depth_mapDTreeVars]
    exact hdepth₀.trans_eq (by dsimp [w]; ring)
  · rwa [approxFraction_mapDTreeVars_equiv]

/-- Side-by-side comparison of the three classical simulation regimes for any $t$-query
`BlockDisjointQQA` ($t \ge 1$, $\varepsilon, \delta > 0$): $16 t^3 / (\varepsilon^4 \delta^3)$
adaptive queries, $4 t^2 / (\varepsilon^2 \delta^2)$ adaptive queries, and
$t^2 / (\varepsilon^2 \delta)$ non-adaptive queries. -/
theorem BlockDisjointQQA.simulation_comparison {n t : ℕ} (ht : 1 ≤ t)
    (A : BlockDisjointQQA n t) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∃ T₁ : QueryComplexity.DTree (Fin t × Fin n) Bool ℝ,
      (T₁.depth : ℝ) ≤ 16 * (t : ℝ) ^ 3 / (ε ^ 4 * δ ^ 3) ∧
      1 - δ ≤ approxFraction T₁.eval A.amplitude ε) ∧
    (∃ T₂ : QueryComplexity.DTree (Fin t × Fin n) Bool ℝ,
      (T₂.depth : ℝ) ≤ 4 * (t : ℝ) ^ 2 / (ε ^ 2 * δ ^ 2) ∧
      1 - δ ≤ approxFraction T₂.eval A.amplitude ε) ∧
    (∃ C : NonAdaptiveDetQueryAlg (Fin t × Fin n) ℝ,
      (C.numQueries : ℝ) ≤ (t : ℝ) ^ 2 / (ε ^ 2 * δ) ∧
      1 - δ ≤ approxFraction C.eval A.amplitude ε) :=
  ⟨A.exists_dtree_simAA_amplitude ht hε hδ, A.exists_dtree_simInf_amplitude ht hε hδ,
    A.exists_nonAdaptiveDet_sim hε hδ⟩

end Remark37Comparison

/-! ### Section 3: Concrete Quantum Query Circuit Witnesses Across All Four Models -/

section CircuitWitnesses

private lemma diagTensorId_single {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (w : ι → ℝ) (p : ι × κ) :
    diagTensorId w (EuclideanSpace.single p (1 : ℝ)) =
      w p.1 • EuclideanSpace.single p (1 : ℝ) := by
  ext q
  rw [diagTensorId_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : q = p
  · subst h; simp
  · simp [EuclideanSpace.single, h]

private lemma norm_inv_sqrt_two_pair {α : Type*} [Fintype α] [DecidableEq α] {a b : α}
    (hab : a ≠ b) :
    ‖(1 / Real.sqrt 2) • EuclideanSpace.single a (1 : ℝ) +
      (1 / Real.sqrt 2) • EuclideanSpace.single b (1 : ℝ)‖ = 1 := by
  set v : EuclideanSpace ℝ α :=
    (1 / Real.sqrt 2) • EuclideanSpace.single a (1 : ℝ) +
      (1 / Real.sqrt 2) • EuclideanSpace.single b (1 : ℝ)
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real]
    simp only [EuclideanSpace.single, PiLp.single_apply, hab, hab.symm, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  nlinarith [norm_nonneg v, hsq]

private def rankOneUnitProj {α : Type*} [Fintype α] (w : EuclideanSpace ℝ α) :
    EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ inner ℝ w ψ • w
      map_add' := fun ψ₁ ψ₂ ↦ by rw [inner_add_right, add_smul]
      map_smul' := fun c ψ ↦ by simp [inner_smul_right, mul_smul] }

private lemma rankOneUnitProj_apply {α : Type*} [Fintype α] (w ψ : EuclideanSpace ℝ α) :
    rankOneUnitProj w ψ = inner ℝ w ψ • w := rfl

private lemma isSelfAdjoint_rankOneUnitProj {α : Type*} [Fintype α] (w : EuclideanSpace ℝ α) :
    IsSelfAdjoint (rankOneUnitProj w) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change inner ℝ (inner ℝ w u • w) v = inner ℝ u (inner ℝ w v • w)
  rw [inner_smul_left, inner_smul_right, real_inner_comm u w]
  simp [mul_comm]

private lemma isIdempotent_rankOneUnitProj {α : Type*} [Fintype α] {w : EuclideanSpace ℝ α}
    (hw : ‖w‖ = 1) : (rankOneUnitProj w).comp (rankOneUnitProj w) = rankOneUnitProj w := by
  ext ψ i
  change (inner ℝ w (inner ℝ w ψ • w) • w) i = (inner ℝ w ψ • w) i
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hw]
  simp

private lemma norm_rankOneUnitProj_le_one {α : Type*} [Fintype α] {w : EuclideanSpace ℝ α}
    (hw : ‖w‖ = 1) : ‖rankOneUnitProj w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [rankOneUnitProj_apply, norm_smul, Real.norm_eq_abs, hw, mul_one, one_mul]
  exact (abs_real_inner_le_norm w ψ).trans_eq (by rw [hw, one_mul])

/-- Explicit $t$-query `BlockDisjointQQA` querying coordinate $0$ of each of the $t$ blocks, whose
output amplitude is identically the extremal product `blockFirstProd t hn`. -/
def blockFirstProdQQA {n : ℕ} (t : ℕ) (hn : 1 ≤ n) : BlockDisjointQQA n t where
  d := 1
  u := EuclideanSpace.single (⟨0, by omega⟩, 0) 1
  v := EuclideanSpace.single (⟨0, by omega⟩, 0) 1
  norm_u := by simp
  norm_v := by simp
  ops _ := ContinuousLinearMap.id ℝ _
  norm_ops _ := ContinuousLinearMap.norm_id_le

/-- The output amplitude of `blockFirstProdQQA t hn` equals `blockFirstProd t hn` on every input,
realizing the extremal first-coordinate product as a genuine `BlockDisjointQQA` circuit. -/
theorem amplitude_blockFirstProdQQA {n : ℕ} (t : ℕ) (hn : 1 ≤ n) :
    (blockFirstProdQQA t hn).amplitude = blockFirstProd t hn := by
  funext x
  rw [BlockDisjointQQA.amplitude_apply, blockFirstProd_apply]
  let e₀ : EuclideanSpace ℝ (Fin (2 * n) × Fin 1) :=
    EuclideanSpace.single (⟨0, by omega⟩, (0 : Fin 1)) (1 : ℝ)
  change inner ℝ e₀ (clmFinProd (fun s : Fin t ↦
      (diagTensorId (κ := Fin 1) (oracleVec (fun j ↦ x (s, j)))).comp
        (ContinuousLinearMap.id ℝ _)) e₀) =
    ∏ s : Fin t, CommunicationComplexity.boolSign (x (s, ⟨0, hn⟩))
  have hprod : ∀ (k : ℕ) (y : Fin k × Fin n → Bool),
      clmFinProd (fun s : Fin k ↦
        (diagTensorId (κ := Fin 1) (oracleVec (fun j ↦ y (s, j)))).comp
          (ContinuousLinearMap.id ℝ _)) e₀ =
      (∏ s : Fin k, CommunicationComplexity.boolSign (y (s, ⟨0, hn⟩))) • e₀ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro y
      rw [clmFinProd_succ, Fin.prod_univ_succ]
      have htail : (Fin.tail fun s : Fin (k + 1) ↦
          (diagTensorId (κ := Fin 1) (oracleVec (fun j ↦ y (s, j)))).comp
            (ContinuousLinearMap.id ℝ _)) =
          fun s : Fin k ↦
            (diagTensorId (κ := Fin 1) (oracleVec (fun j ↦ y (s.succ, j)))).comp
              (ContinuousLinearMap.id ℝ _) := rfl
      rw [htail, ContinuousLinearMap.comp_apply, ih (fun p ↦ y (p.1.succ, p.2)), map_smul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      dsimp only [e₀]
      rw [diagTensorId_single, smul_smul]
      congr 1
      rw [mul_comm]
      congr 1
      exact oracleVec_apply_lt (fun j ↦ y (0, j)) (j := ⟨0, by omega⟩) hn
  rw [hprod t x, inner_smul_right, EuclideanSpace.inner_single_left]
  simp [e₀]

private def twoBitPlusVec : EuclideanSpace ℝ (Fin (2 * 2) × Fin 1) :=
  (1 / Real.sqrt 2) • EuclideanSpace.single ((0 : Fin (2 * 2)), (0 : Fin 1)) (1 : ℝ) +
    (1 / Real.sqrt 2) • EuclideanSpace.single ((1 : Fin (2 * 2)), (0 : Fin 1)) (1 : ℝ)

private lemma norm_twoBitPlusVec : ‖twoBitPlusVec‖ = 1 :=
  norm_inv_sqrt_two_pair (by decide)

/-- Concrete $1$-query `StandardQQA` on $2$-bit inputs preparing the interference state
$(x_0 |0\rangle + x_1 |1\rangle) / \sqrt{2}$ and projecting onto $|+\rangle$, with acceptance
probability $(1 + x_0 x_1) / 2$. -/
def standardTwoBitQQA : StandardQQA 2 1 where
  d := 1
  initState := twoBitPlusVec
  norm_initState := norm_twoBitPlusVec.le
  unitaries _ := ContinuousLinearMap.id ℝ _
  norm_unitaries _ := ContinuousLinearMap.norm_id_le
  measProj := rankOneUnitProj twoBitPlusVec
  isSelfAdjoint_measProj := isSelfAdjoint_rankOneUnitProj twoBitPlusVec
  isIdempotent_measProj := isIdempotent_rankOneUnitProj norm_twoBitPlusVec
  norm_measProj := norm_rankOneUnitProj_le_one norm_twoBitPlusVec

private lemma fourierLevelL1_two_twoBitHalfParity :
    fourierLevelL1 2 (fun x : Fin 2 → Bool ↦
      ((CommunicationComplexity.boolSign (x 0) +
        CommunicationComplexity.boolSign (x 1)) / 2) ^ 2) = 1 / 2 := by
  have hprob : (fun x : Fin 2 → Bool ↦
      ((CommunicationComplexity.boolSign (x 0) +
        CommunicationComplexity.boolSign (x 1)) / 2) ^ 2) = fun x : Fin 2 → Bool ↦
      (1 / 2 : ℝ) * BooleanFunction.walshChar ∅ x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {(0 : Fin 2), 1} x := by
    funext x
    rw [BooleanFunction.walshChar_empty,
      BooleanFunction.walshChar_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      BooleanFunction.walshChar_singleton]
    have hs0 := CommunicationComplexity.boolSign_mul_self (x 0)
    have hs1 := CommunicationComplexity.boolSign_mul_self (x 1)
    linear_combination (hs0 + hs1) / 4
  have huniv2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{(0 : Fin 2), 1}} := by
    ext S; rw [Finset.mem_powersetCard, Finset.mem_singleton]
    refine ⟨fun ⟨_, hcard⟩ ↦ ?_, fun hS ↦ by subst hS; decide⟩
    have hsub : S ⊆ {(0 : Fin 2), 1} := fun i _ ↦ by fin_cases i <;> simp
    exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  rw [fourierLevelL1_def, huniv2, Finset.sum_singleton, hprob,
    BooleanFunction.fourierCoeff_add, BooleanFunction.fourierCoeff_smul,
    BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar,
    BooleanFunction.fourierCoeff_walshChar]
  have hne : (∅ : Finset (Fin 2)) ≠ {(0 : Fin 2), 1} := by decide
  simp [hne]

/-- `standardTwoBitQQA` has strictly positive highest-level Walsh–Fourier mass
`fourierLevelL1 2 standardTwoBitQQA.acceptProb = 1 / 2`. -/
theorem fourierLevelL1_two_standardTwoBitQQA :
    fourierLevelL1 2 standardTwoBitQQA.acceptProb = 1 / 2 := by
  have heq : standardTwoBitQQA.acceptProb = fun x : Fin 2 → Bool ↦
      ((CommunicationComplexity.boolSign (x 0) +
        CommunicationComplexity.boolSign (x 1)) / 2) ^ 2 := by
    funext x
    rw [StandardQQA.acceptProb_apply, StandardQQA.finalState_apply, clmFinProd_one]
    change ‖rankOneUnitProj twoBitPlusVec
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * 2) × Fin 1))).comp
        (diagTensorId (oracleVec x)) twoBitPlusVec)‖ ^ 2 = _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, rankOneUnitProj_apply,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_twoBitPlusVec, one_pow, mul_one]
    congr 1
    dsimp only [twoBitPlusVec]
    rw [map_add, map_smul, map_smul, diagTensorId_single, diagTensorId_single]
    have h0 : oracleVec x (0 : Fin (2 * 2)) = CommunicationComplexity.boolSign (x 0) :=
      oracleVec_apply_lt x (by decide)
    have h1 : oracleVec x (1 : Fin (2 * 2)) = CommunicationComplexity.boolSign (x 1) :=
      oracleVec_apply_lt x (by decide)
    rw [h0, h1]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real]
    have hne : ((0 : Fin (2 * 2)), (0 : Fin 1)) ≠ ((1 : Fin (2 * 2)), (0 : Fin 1)) := by decide
    simp only [EuclideanSpace.single, PiLp.single_apply, hne, hne.symm, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h2]
    ring
  rw [heq, fourierLevelL1_two_twoBitHalfParity]

private def fourBitPlusVec : EuclideanSpace ℝ (Fin 4) :=
  (1 / Real.sqrt 2) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
    (1 / Real.sqrt 2) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)

private lemma norm_fourBitPlusVec : ‖fourBitPlusVec‖ = 1 :=
  norm_inv_sqrt_two_pair (by decide)

/-- Concrete $1$-round `BoundedAdaptivityQQA` on $2$-bit inputs realizing the degree-$2$
interference acceptance probability $(1 + x_0 x_1) / 2$ with `fourierLevelL1 2 = 1 / 2`. -/
def boundedAdaptTwoBitQQA : BoundedAdaptivityQQA 2 1 (fun _ ↦ 1) where
  d := 4
  dRound _ := 1
  stateEquiv _ :=
    { toFun := fun a ↦ (fun _ ↦ a, 0)
      invFun := fun p ↦ p.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨f, b⟩ ↦ Prod.ext (funext fun i ↦ congrArg f (Subsingleton.elim 0 i))
        (Subsingleton.elim 0 b) }
  initState := fourBitPlusVec
  norm_initState := norm_fourBitPlusVec.le
  unitaries _ := ContinuousLinearMap.id ℝ _
  norm_unitaries _ := ContinuousLinearMap.norm_id_le
  measProj := rankOneUnitProj fourBitPlusVec
  isSelfAdjoint_measProj := isSelfAdjoint_rankOneUnitProj fourBitPlusVec
  isIdempotent_measProj := isIdempotent_rankOneUnitProj norm_fourBitPlusVec
  norm_measProj := norm_rankOneUnitProj_le_one norm_fourBitPlusVec

private lemma fin4_lt_boundedAdapt_d (a : Fin 4) : a.1 < boundedAdaptTwoBitQQA.d := a.2

/-- `boundedAdaptTwoBitQQA` has strictly positive highest-level Walsh–Fourier mass
`fourierLevelL1 2 boundedAdaptTwoBitQQA.acceptProb = 1 / 2`. -/
theorem fourierLevelL1_two_boundedAdaptTwoBitQQA :
    fourierLevelL1 2 boundedAdaptTwoBitQQA.acceptProb = 1 / 2 := by
  have heq : boundedAdaptTwoBitQQA.acceptProb = fun x : Fin 2 → Bool ↦
      ((CommunicationComplexity.boolSign (x 0) +
        CommunicationComplexity.boolSign (x 1)) / 2) ^ 2 := by
    funext x
    let uₓ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun a : Fin 4 ↦
        (boundedAdaptTwoBitQQA.finalState x).ofLp ⟨a.1, fin4_lt_boundedAdapt_d a⟩
    let wₓ : EuclideanSpace ℝ (Fin 4) :=
      ((1 / Real.sqrt 2) * CommunicationComplexity.boolSign (x 0)) •
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      ((1 / Real.sqrt 2) * CommunicationComplexity.boolSign (x 1)) •
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
    have hu : uₓ = wₓ := by
      have hunit : boundedAdaptTwoBitQQA.unitaries (Fin.last 0) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin boundedAdaptTwoBitQQA.d)) := rfl
      have hfs : boundedAdaptTwoBitQQA.finalState x =
          boundedAdaptTwoBitQQA.roundOracleOp (Fin.last 0) x
            boundedAdaptTwoBitQQA.initState := by
        rw [BoundedAdaptivityQQA.finalState_apply, clmFinProd_one, Fin.rev_zero,
          ContinuousLinearMap.comp_apply, hunit, ContinuousLinearMap.id_apply]
      ext a
      have ha : uₓ.ofLp a =
          tensorDiagPow (oracleVec x) 1 (fun _ : Fin 1 ↦ a) * fourBitPlusVec.ofLp a := by
        dsimp only [uₓ]
        rw [hfs]
        exact boundedAdaptTwoBitQQA.roundOracleOp_apply (Fin.last 0) x
          boundedAdaptTwoBitQQA.initState ⟨a.1, fin4_lt_boundedAdapt_d a⟩
      rw [ha, tensorDiagPow_apply, Fin.prod_univ_one]
      dsimp only [fourBitPlusVec, wₓ]
      fin_cases a
      · simp [EuclideanSpace.single]; ring
      · simp [EuclideanSpace.single]; ring
      · simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single]
    rw [BoundedAdaptivityQQA.acceptProb_apply]
    change ‖rankOneUnitProj fourBitPlusVec uₓ‖ ^ 2 = _
    rw [hu, rankOneUnitProj_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_fourBitPlusVec, one_pow, mul_one]
    congr 1
    dsimp only [fourBitPlusVec, wₓ]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real]
    have hne : (0 : Fin 4) ≠ 1 := by decide
    simp only [EuclideanSpace.single, PiLp.single_apply, hne, hne.symm, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h2]
    ring
  rw [heq, fourierLevelL1_two_twoBitHalfParity]

/-- Concrete $2$-query `NonAdaptiveQQA` on $2$-bit inputs preparing the degree-$2$ parity amplitude
$a(x) = \sigma(x_0)\,\sigma(x_1)$ at basis state $((0, 1), 0)$. -/
def nonAdaptiveTwoBitQQA : NonAdaptiveQQA 2 2 where
  d := 1
  initState := EuclideanSpace.single (![(0 : Fin (2 * 2)), (1 : Fin (2 * 2))], (0 : Fin 1)) 1
  norm_initState := by simp
  unitaryOp := ContinuousLinearMap.id ℝ _
  norm_unitaryOp := ContinuousLinearMap.norm_id_le

/-- `nonAdaptiveTwoBitQQA` attains unit spectral $\ell_1$ norm `fourierL1Norm = 1` on a degree-$2$
parity amplitude along a unit measurement vector. -/
theorem fourierL1Norm_nonAdaptiveTwoBitQQA :
    ∃ v : EuclideanSpace ℝ ((Fin 2 → Fin (2 * 2)) × Fin nonAdaptiveTwoBitQQA.d),
      ‖v‖ = 1 ∧
      fourierL1Norm (nonAdaptiveTwoBitQQA.amplitude v) = 1 ∧
      fourierDeg (nonAdaptiveTwoBitQQA.amplitude v) = 2 := by
  let ω₀ : (Fin 2 → Fin (2 * 2)) × Fin nonAdaptiveTwoBitQQA.d :=
    (![(0 : Fin (2 * 2)), (1 : Fin (2 * 2))], ⟨0, Nat.zero_lt_one⟩)
  have hsingle_norm : ‖(EuclideanSpace.single ω₀ 1 :
      EuclideanSpace ℝ ((Fin 2 → Fin (2 * 2)) × Fin nonAdaptiveTwoBitQQA.d))‖ = 1 := by
    let ω₁ : (Fin 2 → Fin (2 * 2)) × Fin 1 := (![(0 : Fin (2 * 2)), (1 : Fin (2 * 2))], 0)
    change ‖(EuclideanSpace.single ω₁ 1 :
      EuclideanSpace ℝ ((Fin 2 → Fin (2 * 2)) × Fin 1))‖ = 1
    simp
  refine ⟨EuclideanSpace.single ω₀ 1, hsingle_norm, ?_⟩
  have hamp : nonAdaptiveTwoBitQQA.amplitude (EuclideanSpace.single ω₀ 1) =
      BooleanFunction.walshChar {(0 : Fin 2), 1} := by
    funext x
    rw [NonAdaptiveQQA.amplitude_apply, NonAdaptiveQQA.finalState_apply]
    let ω₁ : (Fin 2 → Fin (2 * 2)) × Fin 1 := (![(0 : Fin (2 * 2)), (1 : Fin (2 * 2))], 0)
    change inner ℝ (EuclideanSpace.single ω₁ (1 : ℝ))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ((Fin 2 → Fin (2 * 2)) × Fin 1)))
        (diagTensorId (tensorDiagPow (oracleVec x) 2) (EuclideanSpace.single ω₁ (1 : ℝ)))) = _
    rw [ContinuousLinearMap.id_apply, diagTensorId_single, inner_smul_right,
      EuclideanSpace.inner_single_left]
    simp only [ω₁, EuclideanSpace.single, PiLp.single_eq_same, RCLike.conj_to_real,
      mul_one, tensorDiagPow_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : oracleVec x (0 : Fin (2 * 2)) = CommunicationComplexity.boolSign (x 0) :=
      oracleVec_apply_lt x (by decide)
    have h1 : oracleVec x (1 : Fin (2 * 2)) = CommunicationComplexity.boolSign (x 1) :=
      oracleVec_apply_lt x (by decide)
    rw [h0, h1,
      BooleanFunction.walshChar_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      BooleanFunction.walshChar_singleton]
  rw [hamp]
  refine ⟨fourierL1Norm_walshChar _, ?_⟩
  apply le_antisymm (fourierDeg_le_card _)
  rw [fourierDeg_def]
  have hmem : ({(0 : Fin 2), 1} : Finset (Fin 2)) ∈
      (Finset.univ : Finset (Finset (Fin 2))).filter
        (fun S ↦ BooleanFunction.fourierCoeff (BooleanFunction.walshChar {0, 1}) S ≠ 0) := by
    simp [BooleanFunction.fourierCoeff_walshChar]
  exact le_trans (by decide : 2 ≤ ({(0 : Fin 2), 1} : Finset (Fin 2)).card)
    (Finset.le_sup (f := Finset.card) hmem)

end CircuitWitnesses

end Papers.arxiv_2609_05201
