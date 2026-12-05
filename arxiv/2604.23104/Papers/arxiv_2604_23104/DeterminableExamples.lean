module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_23104.DeterminableTensor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-One Determinability Benchmarks and Sharpness Counterexamples

This module formalizes the higher-order tensor benchmarks and sharpness examples of Section 3 inside
`namespace Papers.arxiv_2604_23104` under standard Lean axioms:

1. **Order-`3` `3 × 3 × 3` tensor (`example32Tensor`, `example32Obs`)**: mode-`3` flattening system
   matrix `example32B3`, one-dimensional solution subspaces for the mode-`3` flattening and reshaped
   `3 × 3` matrix, rank-one determinability, and two-dimensional solution subspaces for modes `1`
   and `2`.
2. **Order-`6` `2 × 2 × 3 × 5 × 8 × 9` tensor (`example33Tensor`, `example33Obs`)**: recursive
   reshaping tower `example33ObsB`–`example33ObsE`, stepwise rank-one extractability across modes
   `6, 5, 4, 3`, and rank-one determinability.
3. **Order-`3` `3 × 3 × 4` sharpness example (`example36TensorC`, `example36TensorR`,
   `example36Obs`)**: mode fullness, minor solution subspace dimensions `(3, 3, 2)`, failure of
   rank-one determinability, and unique rank-one completion over `ℂ` and `ℝ`.

## Source correspondence

Formalizes Examples 3.2, 3.3, and 3.6 of Section 3 of
`arXiv:2604.23104v1` (lines 1015–1163 and 1255–1292).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix

/-! ### 0. Shared Subspace Dimension and Stepwise Reduction Helpers -/

section SharedHelpers

private lemma extractableSolSubspace_congr_obs {R_idx C_idx : Type*}
    [DecidableEq R_idx] [LinearOrder R_idx]
    {M₁ M₂ : Matrix R_idx C_idx ℝ} {S : Finset (R_idx × C_idx)}
    (hM : ∀ p ∈ S, M₁ p.1 p.2 = M₂ p.1 p.2) :
    extractableSolSubspace M₁ S = extractableSolSubspace M₂ S := by
  ext x; simp only [mem_extractableSolSubspace_iff_forall]
  exact forall_congr' fun i ↦ forall_congr' fun i' ↦ forall_congr' fun j ↦
    imp_congr_right fun hi ↦ imp_congr_right fun hi' ↦ by rw [hM (i.1, j) hi, hM (i'.1, j) hi']

private lemma isRankOneDeterminable_congr {m : ℕ} {n : Fin m → ℕ}
    {A₁ A₂ : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (h : ∀ idx ∈ Ω, A₁ idx = A₂ idx) :
    IsRankOneDeterminable A₁ Ω ↔ IsRankOneDeterminable A₂ Ω := by
  match m with
  | 0 | 1 => simp
  | 2 =>
    have h₁ := extractableSolSubspace_congr_obs
      (M₁ := orderTwoMatrix A₁) (M₂ := orderTwoMatrix A₂) (S := orderTwoObs Ω) fun p hp ↦ by
      rw [orderTwoMatrix_apply, orderTwoMatrix_apply]; exact h _ (mem_orderTwoObs.mp hp)
    have h₂ := extractableSolSubspace_congr_obs
      (M₁ := (orderTwoMatrix A₁)ᵀ) (M₂ := (orderTwoMatrix A₂)ᵀ)
      (S := transposeObs (orderTwoObs Ω)) fun p hp ↦ by
      rw [transpose_apply, transpose_apply, orderTwoMatrix_apply, orderTwoMatrix_apply]
      exact h _ (mem_orderTwoObs.mp (mem_transposeObs.mp hp))
    rw [isRankOneDeterminable_two_iff, isRankOneDeterminable_two_iff, isRankOneExtractable_iff,
      isRankOneExtractable_iff, isRankOneExtractable_iff, isRankOneExtractable_iff, h₁, h₂]
  | d + 3 =>
    rw [isRankOneDeterminable_add_three_iff, isRankOneDeterminable_add_three_iff]
    refine exists_congr fun k ↦ ?_
    have hk := extractableSolSubspace_congr_obs
      (M₁ := flatMatrix A₁ k) (M₂ := flatMatrix A₂ k) (S := flatObs Ω k) fun p hp ↦ by
      rw [flatMatrix_apply, flatMatrix_apply]; exact h _ (mem_flatObs.mp hp)
    rw [isRankOneExtractable_iff, isRankOneExtractable_iff, hk]

private lemma finrank_extractableSolSubspace_eq_ones_of_completion {R_idx C_idx : Type*}
    [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    {w : R_idx → ℝ} {v : C_idx → ℝ} (hab : IsMatrixRankOneCompletion A Ω w v)
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) :
    Module.finrank ℝ (extractableSolSubspace A Ω) =
      Module.finrank ℝ (extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) Ω) := by
  have hab' := isMatrixRankOneCompletion_iff.mp hab
  have hw : ∀ r : obsRows Ω, w r.1 ≠ 0 := fun r ↦ by
    obtain ⟨j, hj⟩ := mem_obsRows.mp r.2
    exact left_ne_zero_of_mul (hab' (r.1, j) hj ▸ hA (r.1, j) hj)
  have hv : ∀ r : obsRows Ω, ∀ j : C_idx, (r.1, j) ∈ Ω → v j ≠ 0 := fun _ j hj ↦
    right_ne_zero_of_mul (hab' (_, j) hj ▸ hA (_, j) hj)
  let e : extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) Ω ≃ₗ[ℝ]
      extractableSolSubspace A Ω :=
    { toFun := fun y ↦ ⟨fun r ↦ y.1 r * w r.1,
        mem_extractableSolSubspace_iff_forall.mpr fun r r' j hr hr' ↦ by
          have hy := (mem_extractableSolSubspace_iff_forall.mp y.2) r r' j hr hr'
          simp only [of_apply, one_mul] at hy
          rw [hab' _ hr, hab' _ hr']; dsimp only; rw [hy]; ring⟩
      invFun := fun x ↦ ⟨fun r ↦ x.1 r / w r.1,
        mem_extractableSolSubspace_iff_forall.mpr fun r r' j hr hr' ↦ by
          have hx := (mem_extractableSolSubspace_iff_forall.mp x.2) r r' j hr hr'
          rw [hab' _ hr, hab' _ hr'] at hx
          simp only [of_apply, one_mul]; rw [div_eq_div_iff (hw r') (hw r)]
          exact mul_right_cancel₀ (hv r j hr) (by linarith)⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun r ↦ mul_div_cancel_right₀ _ (hw r)
      right_inv := fun x ↦ Subtype.ext <| funext fun r ↦ div_mul_cancel₀ _ (hw r)
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by dsimp; ring }
  exact e.symm.finrank_eq

private lemma finrank_ones_eq_of_components {M C d : ℕ}
    {edges : Finset (Fin M × Fin C)} (hrow_full : obsRows edges = Finset.univ)
    (cls : Fin M → Fin d) (colCls : Fin C → Fin d) (hcol : ∀ p ∈ edges, cls p.1 = colCls p.2)
    (rep : Fin d → Fin M) (hrep : ∀ c : Fin d, cls (rep c) = c)
    (hreach : ∀ i : Fin M, ∃ (m : Fin M) (j₁ : Fin C),
      (rep (cls i), j₁) ∈ edges ∧ (m, j₁) ∈ edges ∧
        (m = i ∨ ∃ j₂ : Fin C, (m, j₂) ∈ edges ∧ (i, j₂) ∈ edges)) :
    Module.finrank ℝ (extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) edges) = d := by
  let onesMat : Matrix (Fin M) (Fin C) ℝ := Matrix.of fun _ _ ↦ 1
  let mkObs (i : Fin M) : obsRows edges := ⟨i, hrow_full ▸ Finset.mem_univ i⟩
  have hstep : ∀ {x : obsRows edges → ℝ}, x ∈ extractableSolSubspace onesMat edges →
      ∀ {i₁ i₂ : Fin M} {j : Fin C}, (i₁, j) ∈ edges → (i₂, j) ∈ edges →
        x (mkObs i₁) = x (mkObs i₂) := fun {x} hx {i₁ i₂ j} h1 h2 ↦ by
    simpa [onesMat] using
      (mem_extractableSolSubspace_iff_forall.mp hx) (mkObs i₂) (mkObs i₁) j h2 h1
  let e : (Fin d → ℝ) ≃ₗ[ℝ] extractableSolSubspace onesMat edges :=
    { toFun := fun p ↦ ⟨fun r ↦ p (cls r.1),
        mem_extractableSolSubspace_iff_forall.mpr fun r r' j hr hr' ↦ by
          simp only [onesMat, of_apply, one_mul, hcol _ hr, hcol _ hr']⟩
      invFun := fun x c ↦ x.1 (mkObs (rep c))
      left_inv := fun p ↦ funext fun c ↦ congrArg p (hrep c)
      right_inv := fun x ↦ Subtype.ext <| funext fun r ↦ by
        obtain ⟨m, j₁, h1, h2, h3⟩ := hreach r.1
        have hm1 := hstep x.2 h1 h2
        rcases h3 with rfl | ⟨j₂, h4, h5⟩
        · exact hm1.trans (congrArg x.1 (Subtype.ext rfl))
        · exact hm1.trans ((hstep x.2 h4 h5).trans (congrArg x.1 (Subtype.ext rfl)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_flatObs_eq_ones_edges {d M : ℕ} {n : Fin (d + 3) → ℕ}
    {A : ((t : Fin (d + 3)) → Fin (n t)) → ℝ} {currObs : Finset ((t : Fin (d + 3)) → Fin (n t))}
    {u : (t : Fin (d + 3)) → Fin (n t) → ℝ} (hu : IsTensorRankOneCompletion A currObs u)
    (hA : ∀ idx ∈ currObs, A idx ≠ 0) (k : Fin (d + 3))
    (rows : Fin M → (s : Fin (d + 2)) → Fin (dropModeDim n k s)) (hinj : Function.Injective rows)
    (mkFull : ((s : Fin (d + 2)) → Fin (dropModeDim n k s)) → Fin (n k) →
      ((t : Fin (d + 3)) → Fin (n t)))
    (hsplit : ∀ r j, modeSplitEquiv n k (mkFull r j) = (r, j))
    (edges : Finset (Fin M × Fin (n k)))
    (hcurr : edges.image (fun p ↦ mkFull (rows p.1) p.2) = currObs)
    (hrow_full : obsRows edges = Finset.univ) (hcol_full : obsCols edges = Finset.univ) :
    Module.finrank ℝ (extractableSolSubspace (flatMatrix A k) (flatObs currObs k)) =
      Module.finrank ℝ (extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) edges) ∧
      reshapeObsSet currObs k = Finset.univ.image rows := by
  have hmk_symm : ∀ r j, (modeSplitEquiv n k).symm (r, j) = mkFull r j := fun r j ↦
    (modeSplitEquiv n k).symm_apply_eq.mpr (hsplit r j).symm
  have hmem_flat : ∀ (r : FlatRowIdx n k) (j : Fin (n k)),
      (r, j) ∈ flatObs currObs k ↔ ∃ i : Fin M, rows i = ofLex r ∧ (i, j) ∈ edges := fun r j ↦ by
    rw [mem_flatObs, ← hcurr, Finset.mem_image, Prod.exists]
    refine ⟨fun ⟨i, j', hij', heq⟩ ↦ ?_, fun ⟨i, hi, hij⟩ ↦ ⟨i, j, hij, by rw [hi, hmk_symm]⟩⟩
    have hsp := congrArg (modeSplitEquiv n k) heq
    rw [hsplit, Equiv.apply_symm_apply] at hsp
    dsimp only at hsp
    obtain ⟨h1, h2⟩ := Prod.mk.inj hsp
    exact ⟨i, h1, h2 ▸ hij'⟩
  have hobs_rows : ∀ r : FlatRowIdx n k,
      r ∈ obsRows (flatObs currObs k) ↔ ∃ i : Fin M, rows i = ofLex r := fun r ↦ by
    rw [mem_obsRows]; simp only [hmem_flat]
    refine ⟨fun ⟨_, i, hi, _⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    obtain ⟨j, hij⟩ := mem_obsRows.mp (hrow_full ▸ Finset.mem_univ i)
    exact ⟨j, i, hi, hij⟩
  have hreshape : reshapeObsSet currObs k = Finset.univ.image rows := by
    ext s; rw [mem_reshapeObsSet, hobs_rows, ofLex_toLex]; simp [Finset.mem_image]
  have hab : IsMatrixRankOneCompletion (flatMatrix A k) (flatObs currObs k)
      (fun r ↦ outerProd (fun s ↦ u (succAbovePred k s)) (ofLex r)) (u k) := by
    rw [isMatrixRankOneCompletion_flatMatrix_iff, insertModeTuple_drop_self]; exact hu
  have hones := finrank_extractableSolSubspace_eq_ones_of_completion hab
    fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp)
  let eR : obsRows edges ≃ obsRows (flatObs currObs k) :=
    { toFun := fun i ↦ ⟨toLex (rows i.1), (hobs_rows _).mpr ⟨i.1, rfl⟩⟩
      invFun := fun r ↦ ⟨Classical.choose ((hobs_rows r.1).mp r.2), hrow_full ▸ Finset.mem_univ _⟩
      left_inv := fun i ↦ Subtype.ext <| hinj <|
        Classical.choose_spec ((hobs_rows (toLex (rows i.1))).mp ((hobs_rows _).mpr ⟨i.1, rfl⟩))
      right_inv := fun r ↦ Subtype.ext <| ofLex.injective <|
        Classical.choose_spec ((hobs_rows r.1).mp r.2) }
  let eC : obsCols edges ≃ obsCols (flatObs currObs k) :=
    ⟨fun j ↦ ⟨j.1, by
        obtain ⟨i, hij⟩ := mem_obsCols.mp j.2
        exact mem_obsCols.mpr ⟨toLex (rows i), (hmem_flat _ _).mpr ⟨i, rfl, hij⟩⟩⟩,
      fun j ↦ ⟨j.1, by rw [hcol_full]; exact Finset.mem_univ j.1⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hfin := finrank_extractableSolSubspace_eq_of_obsEquiv
    (A₁ := Matrix.of fun _ _ ↦ (1 : ℝ)) (A₂ := Matrix.of fun _ _ ↦ (1 : ℝ)) eR eC
    (fun i j ↦ by
      change (i.1, j.1) ∈ edges ↔ (toLex (rows i.1), j.1) ∈ flatObs currObs k
      rw [hmem_flat, ofLex_toLex]
      exact ⟨fun h ↦ ⟨i.1, rfl, h⟩, fun ⟨i', hi', h⟩ ↦ hinj hi' ▸ h⟩)
    (fun _ _ _ ↦ rfl)
  exact ⟨hones.trans hfin.symm, hreshape⟩

private lemma reach_col_step {R C : Type*} {Ω : Finset (R × C)} {j₀ j₁ j₂ : C} (i : R)
    (hr : (obsBipartiteGraph Ω).Reachable (Sum.inr j₀) (Sum.inr j₁))
    (h1 : (i, j₁) ∈ Ω) (h2 : (i, j₂) ∈ Ω) :
    (obsBipartiteGraph Ω).Reachable (Sum.inr j₀) (Sum.inr j₂) :=
  hr.trans (((obsBipartiteGraph_adj_inr_inl Ω j₁ i).mpr h1).reachable.trans
    ((obsBipartiteGraph_adj_inl_inr Ω i j₂).mpr h2).reachable)

private lemma obsBipartiteGraph_connected_of_cols_reachable {R C : Type*} [Fintype R]
    [DecidableEq R] {Ω : Finset (R × C)} (hrow : obsRows Ω = Finset.univ) (j₀ : C)
    (hcols : ∀ j : C, (obsBipartiteGraph Ω).Reachable (Sum.inr j₀) (Sum.inr j)) :
    (obsBipartiteGraph Ω).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨Sum.inr j₀, ?_⟩
  rintro (i | j)
  · obtain ⟨j, hij⟩ := mem_obsRows.mp (hrow ▸ Finset.mem_univ i)
    exact (hcols j).trans ((obsBipartiteGraph_adj_inr_inl Ω j i).mpr hij).reachable
  · exact hcols j

end SharedHelpers

/-! ### 1. Example 3.2: `3 × 3 × 3` Rank-One Determinable Tensor and System Matrix `B^{(3)}` -/

section Example32

/-- Partially observed `3 × 3 × 3` tensor from Example 3.2 with `8` nonzero observed entries. -/
def example32Tensor (idx : (t : Fin 3) → Fin 3) : ℝ :=
  match idx 0, idx 1, idx 2 with
  | 0, 0, 0 => -1 | 1, 1, 0 => -1 | 2, 0, 0 => -1 | 0, 2, 1 => 1
  | 2, 0, 1 => -1 | 1, 2, 2 => 1  | 2, 0, 2 => 1  | 2, 1, 2 => -1
  | _, _, _ => 0

/-- Observation set of `8` multi-indices for `example32Tensor` (`0`-based). -/
def example32Obs : Finset ((t : Fin 3) → Fin 3) :=
  {![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 2, 1],
   ![2, 0, 1], ![1, 2, 2], ![2, 0, 2], ![2, 1, 2]}

/-- Reshaped `2`-mode observation set `S_1^{(3)}` of `6` index pairs for `example32Obs`. -/
def example32ReshapeObs : Finset ((t : Fin 2) → Fin 3) :=
  {![0, 0], ![0, 2], ![1, 1], ![1, 2], ![2, 0], ![2, 1]}

/-- Explicit `7 × 6` minor system matrix `B^{(3)}` for the mode-`3` flattening of `example32Tensor`.
-/
def example32B3 : Matrix (Fin 7) (Fin 6) ℝ :=
  !![1, 0, -1,  0,  0, 0;
     1, 0,  0,  0, -1, 0;
     0, 0,  1,  0, -1, 0;
     0, 1,  0,  0,  1, 0;
     0, 0,  0, -1,  1, 0;
     0, 0,  0,  1,  0, 1;
     0, 0,  0,  0,  1, 1]

/-- Rank-one factor vectors `((1, -1, 1), (-1, 1, 1), (1, 1, -1))` completing `example32Tensor`. -/
def example32Factors : (t : Fin 3) → Fin 3 → ℝ :=
  ![![1, -1, 1], ![-1, 1, 1], ![1, 1, -1]]

/-- `example32Factors` is a rank-one completion of `(example32Tensor, example32Obs)`. -/
theorem isTensorRankOneCompletion_example32 :
    IsTensorRankOneCompletion example32Tensor example32Obs example32Factors := by
  rw [isTensorRankOneCompletion_iff]; intro idx hidx
  fin_cases hidx <;>
    norm_num [example32Tensor, example32Factors, outerProd_apply, Fin.prod_univ_three]

private lemma modeSplitEquiv_three_two (s : (t : Fin 2) → Fin 3) (j : Fin 3) :
    modeSplitEquiv (fun _ : Fin 3 ↦ 3) 2 ![s 0, s 1, j] = (s, j) := by
  refine Prod.ext (funext fun t ↦ ?_) (modeSplitEquiv_snd _ _ _)
  rw [modeSplitEquiv_fst]; fin_cases t <;> simp [succAbovePred_def]

private lemma modeSplitEquiv_symm_three_two (s : (t : Fin 2) → Fin 3) (j : Fin 3) :
    (modeSplitEquiv (fun _ : Fin 3 ↦ 3) 2).symm (s, j) = ![s 0, s 1, j] :=
  (modeSplitEquiv (fun _ : Fin 3 ↦ 3) 2).symm_apply_eq.mpr (modeSplitEquiv_three_two s j).symm

/-- Verification that `reshapeObsSet example32Obs 2` equals `example32ReshapeObs`. -/
theorem reshapeObsSet_example32Obs_eq :
    reshapeObsSet example32Obs 2 = example32ReshapeObs := by
  ext s; rw [mem_reshapeObsSet, mem_obsRows]
  rw [exists_congr fun j ↦ by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_two]]
  revert s; decide

private def ex32ColSlice : Fin 6 → (t : Fin 2) → Fin 3 :=
  ![![0, 0], ![0, 2], ![1, 1], ![1, 2], ![2, 0], ![2, 1]]

private lemma strictMono_toLex_ex32ColSlice :
    StrictMono (fun c : Fin 6 ↦ toLex (ex32ColSlice c)) := by
  rw [Fin.strictMono_iff_lt_succ]; intro c
  change Pi.Lex (· < ·) (· < ·) (ex32ColSlice c.castSucc) (ex32ColSlice c.succ)
  fin_cases c <;>
    first
      | exact ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), by decide⟩
      | exact ⟨1, fun j hj ↦ (by fin_cases j <;> first | rfl | exact absurd hj (by decide)),
          by decide⟩

/-- Order isomorphism `Fin 6 ≃o obsRows (flatObs example32Obs 2)` enumerating `S_1^{(3)}` in
lexicographical order. -/
noncomputable def example32ColOrderIso : Fin 6 ≃o obsRows (flatObs example32Obs 2) :=
  StrictMono.orderIsoOfSurjective
    (fun c ↦ ⟨toLex (ex32ColSlice c), by
      rw [← mem_reshapeObsSet, reshapeObsSet_example32Obs_eq]; revert c; decide⟩)
    (fun _ _ hab ↦ strictMono_toLex_ex32ColSlice hab)
    (fun ⟨r, hr⟩ ↦ by
      have hmem : ofLex r ∈ example32ReshapeObs := by
        rw [← reshapeObsSet_example32Obs_eq, mem_reshapeObsSet]; exact hr
      fin_cases hmem <;>
        [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩;
         exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩])

private def ex32RowPair : Fin 7 → Fin 3 × Fin 6 × Fin 6 :=
  ![(0, 0, 2), (0, 0, 4), (0, 2, 4), (1, 1, 4), (2, 3, 4), (2, 3, 5), (2, 4, 5)]

private def ex32RowTriple (q : Fin 7) :
    Fin 3 × FlatRowIdx (fun _ : Fin 3 ↦ 3) 2 × FlatRowIdx (fun _ : Fin 3 ↦ 3) 2 :=
  ((ex32RowPair q).1, toLex (ex32ColSlice (ex32RowPair q).2.1),
    toLex (ex32ColSlice (ex32RowPair q).2.2))

private lemma ex32RowTriple_prop (q : Fin 7) :
    ((ex32RowTriple q).2.1, (ex32RowTriple q).1) ∈ flatObs example32Obs 2 ∧
      ((ex32RowTriple q).2.2, (ex32RowTriple q).1) ∈ flatObs example32Obs 2 ∧
      (ex32RowTriple q).2.1 < (ex32RowTriple q).2.2 := by
  have hmem : ∀ (c : Fin 6) (j : Fin 3),
      (toLex (ex32ColSlice c), j) ∈ flatObs example32Obs 2 ↔
        ![ex32ColSlice c 0, ex32ColSlice c 1, j] ∈ example32Obs := fun c j ↦ by
    rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_two]
  dsimp only [ex32RowTriple]
  refine ⟨(hmem _ _).mpr ?_, (hmem _ _).mpr ?_, strictMono_toLex_ex32ColSlice ?_⟩ <;>
    (revert q; decide)

/-- Bijection `Fin 7 ≃ ExtractableRowIdx (flatObs example32Obs 2)` enumerating the `7` homogeneous
minor equations of `(flatMatrix example32Tensor 2, flatObs example32Obs 2)` in lexicographical
`(j, i, i')` order. -/
noncomputable def example32RowEquiv : Fin 7 ≃ ExtractableRowIdx (flatObs example32Obs 2) :=
  Equiv.ofBijective (fun q ↦ ⟨ex32RowTriple q, ex32RowTriple_prop q⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, ?_⟩
    · have hval := congrArg Subtype.val hab
      simp only [ex32RowTriple, Prod.mk.injEq, strictMono_toLex_ex32ColSlice.injective.eq_iff]
        at hval
      clear hab; revert a b hval; decide
    · rw [Fintype.card_fin, card_extractableRowIdx]
      have hcols : obsCols (flatObs example32Obs 2) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun j ↦ mem_obsCols.mpr <| by
          fin_cases j
          · exact ⟨_, (ex32RowTriple_prop 0).1⟩
          · exact ⟨_, (ex32RowTriple_prop 3).1⟩
          · exact ⟨_, (ex32RowTriple_prop 4).1⟩
      have hslice_card (j : Fin 3) :
          (obsColSlice (flatObs example32Obs 2) j).card = if j = 1 then 2 else 3 := by
        have hmap : obsColSlice (flatObs example32Obs 2) j =
            (Finset.univ.filter fun s : (t : Fin 2) → Fin 3 ↦
              ![s 0, s 1, j] ∈ example32Obs).map
              ⟨fun s ↦ (toLex s, j), fun _ _ h ↦ toLex.injective (congrArg Prod.fst h)⟩ := by
          ext ⟨r, j'⟩
          rw [mem_obsColSlice, Finset.mem_map, mem_flatObs]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hr, rfl⟩ ↦ ⟨ofLex r, ?_, rfl⟩, fun ⟨s, hs, h⟩ ↦ ?_⟩
          · rwa [← modeSplitEquiv_symm_three_two]
          · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
            exact ⟨by rw [← h1, ofLex_toLex, modeSplitEquiv_symm_three_two]; exact hs, rfl⟩
        rw [hmap, Finset.card_map]; clear hmap; revert j; decide
      rw [hcols, Fin.sum_univ_three, hslice_card 0, hslice_card 1, hslice_card 2]; decide

/-- The reindexed mode-`3` minor system matrix `(flatSysMatrix example32Tensor example32Obs 2)`
coincides entry-for-entry with `example32B3`, and `example32RowEquiv` is strictly increasing in
lexicographical `(j, i, i')` order. -/
theorem flatSysMatrix_example32_eq :
    (flatSysMatrix example32Tensor example32Obs 2).submatrix
        example32RowEquiv example32ColOrderIso = example32B3 ∧
      StrictMono (fun q : Fin 7 ↦
        toLex ((example32RowEquiv q).1.1, toLex (example32RowEquiv q).1.2)) := by
  constructor
  · ext q c; rw [submatrix_apply, flatSysMatrix_def, extractableSysMatrix_apply]
    change (if toLex (ex32ColSlice c) = (ex32RowTriple q).2.1 then
        -flatMatrix example32Tensor 2 (ex32RowTriple q).2.2 (ex32RowTriple q).1
      else if toLex (ex32ColSlice c) = (ex32RowTriple q).2.2 then
        flatMatrix example32Tensor 2 (ex32RowTriple q).2.1 (ex32RowTriple q).1
      else 0) = example32B3 q c
    simp only [ex32RowTriple, strictMono_toLex_ex32ColSlice.injective.eq_iff,
      flatMatrix_apply, ofLex_toLex, modeSplitEquiv_symm_three_two]
    fin_cases q <;> fin_cases c <;> simp [ex32RowPair, ex32ColSlice, example32Tensor, example32B3]
  · rw [Fin.strictMono_iff_lt_succ]; intro q
    change toLex ((ex32RowTriple q.castSucc).1, toLex (ex32RowTriple q.castSucc).2) <
      toLex ((ex32RowTriple q.succ).1, toLex (ex32RowTriple q.succ).2)
    fin_cases q
    · exact Prod.Lex.right _ (Prod.Lex.right _ (strictMono_toLex_ex32ColSlice (by decide)))
    · exact Prod.Lex.right _ (Prod.Lex.left _ _ (strictMono_toLex_ex32ColSlice (by decide)))
    · exact Prod.Lex.left _ _ (by decide)
    · exact Prod.Lex.left _ _ (by decide)
    · exact Prod.Lex.right _ (Prod.Lex.right _ (strictMono_toLex_ex32ColSlice (by decide)))
    · exact Prod.Lex.right _ (Prod.Lex.left _ _ (strictMono_toLex_ex32ColSlice (by decide)))

/-- Spanning solution vector `x^*` on `obsRows (flatObs example32Obs 2)` corresponding via
`example32ColOrderIso` to `![-1, 1, -1, -1, -1, 1]`. -/
noncomputable def example32SolVec : obsRows (flatObs example32Obs 2) → ℝ :=
  ![-1, 1, -1, -1, -1, 1] ∘ example32ColOrderIso.symm

@[simp] theorem example32SolVec_comp_orderIso :
    example32SolVec ∘ example32ColOrderIso = ![-1, 1, -1, -1, -1, 1] := by
  ext c; simp [example32SolVec]

/-- The mode-`3` minor solution subspace is spanned by `example32SolVec`, the reshaped `3 × 3`
matrix minor solution subspace is spanned by `(1, -1, 1)`, and `(example32Tensor, example32Obs)` is
rank-one determinable with a unique rank-one completion. -/
theorem isRankOneDeterminable_example32 :
    extractableSolSubspace (flatMatrix example32Tensor 2) (flatObs example32Obs 2) =
        Submodule.span ℝ {example32SolVec} ∧
      IsRankOneExtractable (flatMatrix example32Tensor 2) (flatObs example32Obs 2) ∧
      extractableSolSubspace (orderTwoMatrix (reshapeObsTensor example32SolVec))
          (orderTwoObs (reshapeObsSet example32Obs 2)) =
        Submodule.span ℝ {fun r ↦ ![1, -1, 1] r.1} ∧
      IsRankOneExtractable (orderTwoMatrix (reshapeObsTensor example32SolVec))
        (orderTwoObs (reshapeObsSet example32Obs 2)) ∧
      IsRankOneDeterminable example32Tensor example32Obs ∧
      HasUniqueTensorRankOneCompletion example32Tensor example32Obs := by
  have hker_B3 : ∀ y : Fin 6 → ℝ,
      example32B3 *ᵥ y = 0 ↔ ∃ α : ℝ, α • ![-1, 1, -1, -1, -1, 1] = y := fun y ↦ by
    have hrow : ∀ q : Fin 7, (example32B3 *ᵥ y) q =
        ![y 0 - y 2, y 0 - y 4, y 2 - y 4, y 1 + y 4, -y 3 + y 4, y 3 + y 5, y 4 + y 5] q := by
      intro q; fin_cases q <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_six, example32B3, sub_eq_add_neg]
    constructor
    · intro hy
      have hr : ∀ q, _ := fun q ↦ (hrow q).symm.trans (congrFun hy q)
      have h0 := hr 0; have h1 := hr 1; have h3 := hr 3; have h4 := hr 4; have h6 := hr 6
      dsimp at h0 h1 h3 h4 h6
      refine ⟨-y 4, funext fun c ↦ ?_⟩; fin_cases c <;> dsimp <;> linarith
    · rintro ⟨α, rfl⟩; ext q; rw [hrow]; fin_cases q <;> simp
  have hsub_mv : ∀ x : obsRows (flatObs example32Obs 2) → ℝ, ∀ q : Fin 7,
      (example32B3 *ᵥ (x ∘ example32ColOrderIso)) q =
        (flatSysMatrix example32Tensor example32Obs 2 *ᵥ x) (example32RowEquiv q) := fun x q ↦ by
    rw [← flatSysMatrix_example32_eq.1, mulVec, mulVec, dotProduct, dotProduct]
    exact Fintype.sum_equiv example32ColOrderIso.toEquiv _ _ fun c ↦ rfl
  have hmem_sol : ∀ x : obsRows (flatObs example32Obs 2) → ℝ,
      x ∈ extractableSolSubspace (flatMatrix example32Tensor 2) (flatObs example32Obs 2) ↔
        ∃ α : ℝ, α • example32SolVec = x := fun x ↦ by
    rw [← ker_mulVecLin_extractableSysMatrix, LinearMap.mem_ker, mulVecLin_apply,
      ← flatSysMatrix_def]
    have hiff : flatSysMatrix example32Tensor example32Obs 2 *ᵥ x = 0 ↔
        example32B3 *ᵥ (x ∘ example32ColOrderIso) = 0 :=
      ⟨fun hx ↦ funext fun q ↦ (hsub_mv x q).trans (congrFun hx _),
       fun hx ↦ funext fun r ↦ by
         simpa [Equiv.apply_symm_apply] using (hsub_mv x (example32RowEquiv.symm r)).symm.trans
           (congrFun hx _)⟩
    rw [hiff, hker_B3]
    refine exists_congr fun α ↦ ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ funext fun c ↦ ?_⟩
    · simpa [example32SolVec] using congrFun h (example32ColOrderIso.symm r)
    · simpa [example32SolVec] using congrFun h (example32ColOrderIso c)
  have hspan : extractableSolSubspace (flatMatrix example32Tensor 2) (flatObs example32Obs 2) =
      Submodule.span ℝ {example32SolVec} := by ext x; rw [hmem_sol, Submodule.mem_span_singleton]
  have hx_ne : example32SolVec ≠ 0 := fun h0 ↦ by
    have := congrFun h0 (example32ColOrderIso 0); norm_num [example32SolVec] at this
  have hext2 : IsRankOneExtractable (flatMatrix example32Tensor 2) (flatObs example32Obs 2) :=
    isRankOneExtractable_iff_exists_nonzero_span.mpr
      ⟨example32SolVec, (hmem_sol _).mpr ⟨1, one_smul _ _⟩, hx_ne, fun w hw ↦ (hmem_sol w).mp hw⟩
  let A_mat := orderTwoMatrix (reshapeObsTensor example32SolVec)
  let S_mat := orderTwoObs (reshapeObsSet example32Obs 2)
  have hS_eq : S_mat = {(0, 0), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1)} := by
    ext ⟨i, j⟩; simp only [S_mat, mem_orderTwoObs, reshapeObsSet_example32Obs_eq]
    revert i j; decide
  have hA_val : ∀ c : Fin 6,
      A_mat (ex32ColSlice c 0) (ex32ColSlice c 1) = ![-1, 1, -1, -1, -1, 1] c := fun c ↦ by
    have heq_s : orderTwoIdx (n := dropModeDim (fun _ : Fin 3 ↦ 3) 2)
        (ex32ColSlice c 0) (ex32ColSlice c 1) = ex32ColSlice c := by funext t; fin_cases t <;> rfl
    dsimp only [A_mat]
    rw [orderTwoMatrix_apply, heq_s, reshapeObsTensor_of_mem _ (mem_reshapeObsSet.mpr
      (by rw [← mem_reshapeObsSet, reshapeObsSet_example32Obs_eq]; revert c; decide))]
    exact congrFun example32SolVec_comp_orderIso c
  have hcomp_mat : IsMatrixRankOneCompletion A_mat S_mat ![1, -1, 1] ![-1, 1, 1] :=
    isMatrixRankOneCompletion_iff.mpr fun p hp ↦ by
      rw [hS_eq] at hp; fin_cases hp
      · simpa [ex32ColSlice] using hA_val 0
      · simpa [ex32ColSlice] using hA_val 1
      · simpa [ex32ColSlice] using hA_val 2
      · simpa [ex32ColSlice] using hA_val 3
      · simpa [ex32ColSlice] using hA_val 4
      · simpa [ex32ColSlice] using hA_val 5
  have hext_mat : IsRankOneExtractable A_mat S_mat := by
    refine isRankOneExtractable_of_connected_of_completable ?_ ?_
      (isMatrixRankOneCompletable_iff.mpr ⟨_, _, hcomp_mat⟩)
    · intro p hp; rw [isMatrixRankOneCompletion_iff.mp hcomp_mat p hp]
      rw [hS_eq] at hp; fin_cases hp <;> norm_num
    · rw [hS_eq]
      refine obsBipartiteGraph_connected_of_cols_reachable
        (by rw [obsRows_def]; decide) 0 fun j ↦ ?_
      fin_cases j
      · exact .rfl
      · exact reach_col_step 2 .rfl (by decide) (by decide)
      · exact reach_col_step 0 .rfl (by decide) (by decide)
  let v_mat : obsRows S_mat → ℝ := fun r ↦ ![1, -1, 1] r.1
  have hv_mem : v_mat ∈ extractableSolSubspace A_mat S_mat :=
    mem_extractableSolSubspace_iff_forall.mpr fun r r' j hr hr' ↦ by
      rw [isMatrixRankOneCompletion_iff.mp hcomp_mat _ hr,
        isMatrixRankOneCompletion_iff.mp hcomp_mat _ hr']; dsimp [v_mat]; ring
  have hv_ne : v_mat ≠ 0 := fun h0 ↦ by
    have h0_mem : (0 : Fin 3) ∈ obsRows S_mat := by rw [hS_eq, obsRows_def]; decide
    have := congrFun h0 ⟨0, h0_mem⟩; norm_num [v_mat] at this
  have hspan_mat : extractableSolSubspace A_mat S_mat = Submodule.span ℝ {v_mat} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hv_mem
    · rw [finrank_span_singleton hv_ne, isRankOneExtractable_iff.mp hext_mat]
  have hdet : IsRankOneDeterminable example32Tensor example32Obs :=
    (isRankOneDeterminable_iff_exists_of_three_le (by decide)).mpr
      ⟨2, hext2, example32SolVec, (hmem_sol _).mpr ⟨1, one_smul _ _⟩, hx_ne,
        isRankOneDeterminable_two_iff.mpr (Or.inl hext_mat)⟩
  have hfull : ∀ t : Fin 3, IsModeFull example32Obs t := fun t ↦ by
    rw [isModeFull_iff]; revert t; decide
  have hA_nz : ∀ idx ∈ example32Obs, example32Tensor idx ≠ 0 := by
    intro idx hidx; fin_cases hidx <;> norm_num [example32Tensor]
  exact ⟨hspan, hext2, hspan_mat, hext_mat, hdet,
    hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable hfull hA_nz hdet
      (isTensorRankOneCompletable_iff.mpr ⟨_, isTensorRankOneCompletion_example32⟩)⟩

/-- For `k = 0` and `k = 1`, the minor solution subspace of `(flatMatrix example32Tensor k,
flatObs example32Obs k)` has dimension `2`. -/
theorem finrank_extractableSolSubspace_example32_modes :
    Module.finrank ℝ (extractableSolSubspace (flatMatrix example32Tensor 0)
        (flatObs example32Obs 0)) = 2 ∧
      Module.finrank ℝ (extractableSolSubspace (flatMatrix example32Tensor 1)
        (flatObs example32Obs 1)) = 2 := by
  have hA_nz : ∀ idx ∈ example32Obs, example32Tensor idx ≠ 0 := by
    intro idx hidx; fin_cases hidx <;> norm_num [example32Tensor]
  let rows0 : Fin 7 → (t : Fin 2) → Fin 3 :=
    ![![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 2], ![2, 1], ![2, 2]]
  let edges0 : Finset (Fin 7 × Fin 3) :=
    {(0, 0), (3, 1), (0, 2), (5, 0), (1, 2), (6, 1), (2, 2), (4, 2)}
  let key3 (r : (t : Fin 2) → Fin 3) : ℕ := (r 0).1 * 3 + (r 1).1
  have hinj0 : Function.Injective rows0 :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (key3 ∘ rows0)).injective.of_comp
  have hf0 := (finrank_flatObs_eq_ones_edges isTensorRankOneCompletion_example32 hA_nz 0
    rows0 hinj0 (fun r j ↦ ![j, r 0, r 1])
    (fun r j ↦ Prod.ext (funext fun t ↦ by rw [modeSplitEquiv_fst]; fin_cases t <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    edges0 (by decide) (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide)).1
  have hc0 : Module.finrank ℝ (extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) edges0) = 2 :=
    finrank_ones_eq_of_components (by rw [obsRows_def]; decide)
      ![0, 0, 0, 1, 0, 0, 1] ![0, 1, 0] (by decide) ![0, 3] (by decide) (by decide)
  let rows1 : Fin 7 → (t : Fin 2) → Fin 3 :=
    ![![0, 0], ![0, 1], ![1, 0], ![1, 2], ![2, 0], ![2, 1], ![2, 2]]
  let edges1 : Finset (Fin 7 × Fin 3) :=
    {(0, 0), (2, 1), (4, 0), (1, 2), (5, 0), (3, 2), (6, 0), (6, 1)}
  have hinj1 : Function.Injective rows1 :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (key3 ∘ rows1)).injective.of_comp
  have hf1 := (finrank_flatObs_eq_ones_edges isTensorRankOneCompletion_example32 hA_nz 1
    rows1 hinj1 (fun r j ↦ ![r 0, j, r 1])
    (fun r j ↦ Prod.ext (funext fun t ↦ by rw [modeSplitEquiv_fst]; fin_cases t <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    edges1 (by decide) (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide)).1
  have hc1 : Module.finrank ℝ (extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) edges1) = 2 :=
    finrank_ones_eq_of_components (by rw [obsRows_def]; decide)
      ![0, 1, 0, 1, 0, 0, 0] ![0, 0, 1] (by decide) ![6, 1] (by decide) (by decide)
  exact ⟨hf0.trans hc0, hf1.trans hc1⟩

end Example32

/-! ### 2. Example 3.3: Order-`6` `2 × 2 × 3 × 5 × 8 × 9` Rank-One Determinable Tensor -/

section Example33

/-- Dimension tuple `(2, 2, 3, 5, 8, 9)` of the order-`6` tensor in Example 3.3. -/
@[expose] def example33Dim : Fin 6 → ℕ := ![2, 2, 3, 5, 8, 9]
local instance instNeZeroExample33Dim (t : Fin 6) : NeZero (example33Dim t) :=
  ⟨by fin_cases t <;> decide⟩

/-- Order-`5` prefix dimension tuple `dropModeDim example33Dim 5`. -/
abbrev example33DimB : Fin 5 → ℕ := dropModeDim example33Dim 5
/-- Order-`4` prefix dimension tuple `dropModeDim example33DimB 4`. -/
abbrev example33DimC : Fin 4 → ℕ := dropModeDim example33DimB 4
/-- Order-`3` prefix dimension tuple `dropModeDim example33DimC 3`. -/
abbrev example33DimD : Fin 3 → ℕ := dropModeDim example33DimC 3
/-- Order-`2` prefix dimension tuple `dropModeDim example33DimD 2`. -/
abbrev example33DimE : Fin 2 → ℕ := dropModeDim example33DimD 2

/-- Order-`6` multi-index constructor on `example33Dim`. -/
@[expose] def mkEx33A (i₀ : Fin 2) (i₁ : Fin 2) (i₂ : Fin 3) (i₃ : Fin 5) (i₄ : Fin 8)
    (i₅ : Fin 9) : (t : Fin 6) → Fin (example33Dim t)
  | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃ | ⟨4, _⟩ => i₄ | ⟨5, _⟩ => i₅
/-- Order-`5` multi-index constructor on `example33DimB`. -/
@[expose] def mkEx33B (i₀ : Fin 2) (i₁ : Fin 2) (i₂ : Fin 3) (i₃ : Fin 5) (i₄ : Fin 8) :
    (t : Fin 5) → Fin (example33DimB t)
  | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃ | ⟨4, _⟩ => i₄
/-- Order-`4` multi-index constructor on `example33DimC`. -/
@[expose] def mkEx33C (i₀ : Fin 2) (i₁ : Fin 2) (i₂ : Fin 3) (i₃ : Fin 5) :
    (t : Fin 4) → Fin (example33DimC t)
  | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃
/-- Order-`3` multi-index constructor on `example33DimD`. -/
@[expose] def mkEx33D (i₀ : Fin 2) (i₁ : Fin 2) (i₂ : Fin 3) :
    (t : Fin 3) → Fin (example33DimD t)
  | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂
/-- Order-`2` multi-index constructor on `example33DimE`. -/
@[expose] def mkEx33E (i₀ : Fin 2) (i₁ : Fin 2) : (t : Fin 2) → Fin (example33DimE t)
  | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁

/-- Order-`6` all-ones tensor `example33Tensor = outerProd (fun _ _ ↦ 1)` from Example 3.3. -/
def example33Tensor : ((t : Fin 6) → Fin (example33Dim t)) → ℝ := outerProd (fun _ _ ↦ 1)

@[simp] theorem example33Tensor_apply (idx : (t : Fin 6) → Fin (example33Dim t)) :
    example33Tensor idx = 1 := by simp [example33Tensor, outerProd_apply]

/-- Observed `33`-entry multi-index set `Ω` of the `2 × 2 × 3 × 5 × 8 × 9` tensor (`0`-based). -/
def example33Obs : Finset ((t : Fin 6) → Fin (example33Dim t)) :=
  {mkEx33A 0 1 2 0 2 3, mkEx33A 0 1 2 0 2 5, mkEx33A 0 1 2 0 3 6, mkEx33A 0 1 2 0 3 7,
   mkEx33A 0 1 2 2 5 2, mkEx33A 0 1 2 2 5 5, mkEx33A 1 0 0 0 3 6, mkEx33A 1 0 0 0 3 8,
   mkEx33A 1 0 0 0 7 0, mkEx33A 1 0 0 0 7 4, mkEx33A 1 0 0 1 1 3, mkEx33A 1 0 0 1 1 8,
   mkEx33A 1 0 0 1 4 4, mkEx33A 1 0 0 1 4 5, mkEx33A 1 0 1 3 0 3, mkEx33A 1 0 1 3 0 7,
   mkEx33A 1 0 1 3 5 2, mkEx33A 1 0 1 3 5 7, mkEx33A 1 0 1 4 4 2, mkEx33A 1 0 1 4 4 4,
   mkEx33A 1 0 1 4 7 0, mkEx33A 1 0 1 4 7 3, mkEx33A 1 1 0 3 3 1, mkEx33A 1 1 0 3 3 6,
   mkEx33A 1 1 0 3 6 4, mkEx33A 1 1 0 3 6 7, mkEx33A 1 1 2 2 0 5, mkEx33A 1 1 2 2 0 8,
   mkEx33A 1 1 2 2 6 6, mkEx33A 1 1 2 4 1 3, mkEx33A 1 1 2 4 1 8, mkEx33A 1 1 2 4 2 1,
   mkEx33A 1 1 2 4 2 2}

private def ex33RowsB : Fin 17 → (t : Fin 5) → Fin (example33DimB t) :=
  ![mkEx33B 0 1 2 0 2, mkEx33B 0 1 2 0 3, mkEx33B 0 1 2 2 5, mkEx33B 1 0 0 0 3,
    mkEx33B 1 0 0 0 7, mkEx33B 1 0 0 1 1, mkEx33B 1 0 0 1 4, mkEx33B 1 0 1 3 0,
    mkEx33B 1 0 1 3 5, mkEx33B 1 0 1 4 4, mkEx33B 1 0 1 4 7, mkEx33B 1 1 0 3 3,
    mkEx33B 1 1 0 3 6, mkEx33B 1 1 2 2 0, mkEx33B 1 1 2 2 6, mkEx33B 1 1 2 4 1,
    mkEx33B 1 1 2 4 2]
private def ex33RowsC : Fin 9 → (t : Fin 4) → Fin (example33DimC t) :=
  ![mkEx33C 0 1 2 0, mkEx33C 0 1 2 2, mkEx33C 1 0 0 0, mkEx33C 1 0 0 1, mkEx33C 1 0 1 3,
    mkEx33C 1 0 1 4, mkEx33C 1 1 0 3, mkEx33C 1 1 2 2, mkEx33C 1 1 2 4]
private def ex33RowsD : Fin 5 → (t : Fin 3) → Fin (example33DimD t) :=
  ![mkEx33D 0 1 2, mkEx33D 1 0 0, mkEx33D 1 0 1, mkEx33D 1 1 0, mkEx33D 1 1 2]
private def ex33RowsE : Fin 3 → (t : Fin 2) → Fin (example33DimE t) :=
  ![mkEx33E 0 1, mkEx33E 1 0, mkEx33E 1 1]

/-- Reshaped order-`5` `17`-entry observation set `S_1^{(6)}` (`\mathcal{B}`). -/
def example33ObsB : Finset ((t : Fin 5) → Fin (example33DimB t)) := Finset.univ.image ex33RowsB
/-- Reshaped order-`4` `9`-entry observation set `S_1^{(5)}` (`\mathcal{C}`). -/
def example33ObsC : Finset ((t : Fin 4) → Fin (example33DimC t)) := Finset.univ.image ex33RowsC
/-- Reshaped order-`3` `5`-entry observation set `S_1^{(4)}` (`\mathcal{D}`). -/
def example33ObsD : Finset ((t : Fin 3) → Fin (example33DimD t)) := Finset.univ.image ex33RowsD
/-- Reshaped order-`2` `3`-entry observation set `S_1^{(3)}` (`\mathcal{E}`). -/
def example33ObsE : Finset ((t : Fin 2) → Fin (example33DimE t)) := Finset.univ.image ex33RowsE

private def ex33EdgesA : Finset (Fin 17 × Fin (example33Dim 5)) :=
  {(0, 3), (0, 5), (1, 6), (1, 7), (2, 2), (2, 5), (3, 6), (3, 8), (4, 0), (4, 4), (5, 3),
   (5, 8), (6, 4), (6, 5), (7, 3), (7, 7), (8, 2), (8, 7), (9, 2), (9, 4), (10, 0), (10, 3),
   (11, 1), (11, 6), (12, 4), (12, 7), (13, 5), (13, 8), (14, 6), (15, 3), (15, 8), (16, 1),
   (16, 2)}
private def ex33EdgesB : Finset (Fin 9 × Fin (example33DimB 4)) :=
  {(0, 2), (0, 3), (1, 5), (2, 3), (2, 7), (3, 1), (3, 4), (4, 0), (4, 5), (5, 4), (5, 7),
   (6, 3), (6, 6), (7, 0), (7, 6), (8, 1), (8, 2)}
private def ex33EdgesC : Finset (Fin 5 × Fin (example33DimC 3)) :=
  {(0, 0), (0, 2), (1, 0), (1, 1), (2, 3), (2, 4), (3, 3), (4, 2), (4, 4)}
private def ex33EdgesD : Finset (Fin 3 × Fin (example33DimD 2)) :=
  {(0, 2), (1, 0), (1, 1), (2, 0), (2, 2)}

private lemma step_allOnes_extractable_and_det {d M : ℕ} {n : Fin (d + 3) → ℕ}
    (k : Fin (d + 3)) (hM : 0 < M) (hK : 0 < n k)
    (rows : Fin M → (s : Fin (d + 2)) → Fin (dropModeDim n k s)) (hinj : Function.Injective rows)
    (mkFull : ((s : Fin (d + 2)) → Fin (dropModeDim n k s)) → Fin (n k) →
      ((t : Fin (d + 3)) → Fin (n t)))
    (hsplit : ∀ r j, modeSplitEquiv n k (mkFull r j) = (r, j))
    (edges : Finset (Fin M × Fin (n k)))
    (currObs : Finset ((t : Fin (d + 3)) → Fin (n t)))
    (nextObs : Finset ((s : Fin (d + 2)) → Fin (dropModeDim n k s)))
    (hcurr : edges.image (fun p ↦ mkFull (rows p.1) p.2) = currObs)
    (hnext : Finset.univ.image rows = nextObs)
    (hrow_full : obsRows edges = Finset.univ) (hcol_full : obsCols edges = Finset.univ)
    (hconn : (obsBipartiteGraph edges).Connected) :
    reshapeObsSet currObs k = nextObs ∧
      IsRankOneExtractable (flatMatrix (outerProd (fun _ _ ↦ (1 : ℝ))) k) (flatObs currObs k) ∧
      (IsRankOneDeterminable (outerProd (fun _ _ ↦ (1 : ℝ))) nextObs →
        IsRankOneDeterminable (outerProd (fun _ _ ↦ (1 : ℝ))) currObs) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin (n k)) := ⟨⟨0, hK⟩⟩
  obtain ⟨hfin, hres⟩ := finrank_flatObs_eq_ones_edges
    (A := outerProd (fun _ _ ↦ (1 : ℝ))) (u := fun _ _ ↦ 1)
    (isTensorRankOneCompletion_iff.mpr fun _ _ ↦ rfl) (fun _ _ ↦ by simp [outerProd_apply])
    k rows hinj mkFull hsplit edges hcurr hrow_full hcol_full
  have hext_red : IsRankOneExtractable (Matrix.of fun _ _ ↦ (1 : ℝ)) edges :=
    isRankOneExtractable_of_connected_of_completable (fun _ _ ↦ one_ne_zero) hconn
      (isMatrixRankOneCompletable_iff.mpr
        ⟨fun _ ↦ 1, fun _ ↦ 1, isMatrixRankOneCompletion_iff.mpr fun _ _ ↦ by simp⟩)
  have hext_curr :
      IsRankOneExtractable (flatMatrix (outerProd (fun _ _ ↦ (1 : ℝ))) k) (flatObs currObs k) := by
    rwa [isRankOneExtractable_iff, hfin, ← isRankOneExtractable_iff]
  have hreshape : reshapeObsSet currObs k = nextObs := hres.trans hnext
  refine ⟨hreshape, hext_curr, fun hdet_next ↦ ?_⟩
  rw [isRankOneDeterminable_iff_exists_of_three_le (by omega)]
  let xStar : obsRows (flatObs currObs k) → ℝ := fun _ ↦ 1
  have hx_mem : xStar ∈ extractableSolSubspace
      (flatMatrix (outerProd (fun _ _ ↦ (1 : ℝ))) k) (flatObs currObs k) :=
    mem_extractableSolSubspace_iff_forall.mpr fun _ _ _ _ _ ↦ by
      simp [xStar, flatMatrix_apply, outerProd_apply]
  obtain ⟨r₀, hr₀⟩ := hext_curr.obsRows_nonempty
  refine ⟨k, hext_curr, xStar, hx_mem, fun h0 ↦ one_ne_zero (congrFun h0 ⟨r₀, hr₀⟩), ?_⟩
  refine (isRankOneDeterminable_congr fun slice hs ↦ ?_).mpr (hreshape.symm ▸ hdet_next)
  rw [reshapeObsTensor_of_mem xStar hs]; simp [xStar, outerProd_apply]

/-- Verification of the recursive reshaping tower `Ω → B → C → D → E` in Example 3.3. -/
theorem reshapeObsSet_example33_steps :
    reshapeObsSet example33Obs 5 = example33ObsB ∧
      reshapeObsSet example33ObsB 4 = example33ObsC ∧
      reshapeObsSet example33ObsC 3 = example33ObsD ∧
      reshapeObsSet example33ObsD 2 = example33ObsE ∧
      IsRankOneExtractable (flatMatrix example33Tensor 5) (flatObs example33Obs 5) ∧
      IsRankOneExtractable (flatMatrix (outerProd (fun _ _ ↦ (1 : ℝ))) 4)
        (flatObs example33ObsB 4) ∧
      IsRankOneExtractable (flatMatrix (outerProd (fun _ _ ↦ (1 : ℝ))) 3)
        (flatObs example33ObsC 3) ∧
      IsRankOneExtractable (flatMatrix (outerProd (fun _ _ ↦ (1 : ℝ))) 2)
        (flatObs example33ObsD 2) ∧
      IsRankOneExtractable (orderTwoMatrix (outerProd (fun _ _ ↦ (1 : ℝ))))
        (orderTwoObs example33ObsE) ∧
      IsRankOneDeterminable example33Tensor example33Obs ∧
      HasUniqueTensorRankOneCompletion example33Tensor example33Obs := by
  let keyB (r : (t : Fin 5) → Fin (example33DimB t)) : ℕ :=
    ((((r 0).1 * 2 + (r 1).1) * 3 + (r 2).1) * 5 + (r 3).1) * 8 + (r 4).1
  let keyC (r : (t : Fin 4) → Fin (example33DimC t)) : ℕ :=
    (((r 0).1 * 2 + (r 1).1) * 3 + (r 2).1) * 5 + (r 3).1
  let keyD (r : (t : Fin 3) → Fin (example33DimD t)) : ℕ :=
    ((r 0).1 * 2 + (r 1).1) * 3 + (r 2).1
  let keyE (r : (t : Fin 2) → Fin (example33DimE t)) : ℕ := (r 0).1 * 2 + (r 1).1
  have hinjB : Function.Injective ex33RowsB :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (keyB ∘ ex33RowsB)).injective.of_comp
  have hinjC : Function.Injective ex33RowsC :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (keyC ∘ ex33RowsC)).injective.of_comp
  have hinjD : Function.Injective ex33RowsD :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (keyD ∘ ex33RowsD)).injective.of_comp
  have hinjE : Function.Injective ex33RowsE :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (keyE ∘ ex33RowsE)).injective.of_comp
  have hconnA : (obsBipartiteGraph ex33EdgesA).Connected := by
    refine obsBipartiteGraph_connected_of_cols_reachable (by rw [obsRows_def]; decide) 3 fun j ↦ ?_
    have r3 : (obsBipartiteGraph ex33EdgesA).Reachable (Sum.inr 3) (Sum.inr 3) := .rfl
    have r0 := reach_col_step (j₂ := 0) 10 r3 (by decide) (by decide)
    have r5 := reach_col_step (j₂ := 5) 0 r3 (by decide) (by decide)
    have r7 := reach_col_step (j₂ := 7) 7 r3 (by decide) (by decide)
    have r8 := reach_col_step (j₂ := 8) 5 r3 (by decide) (by decide)
    have r4 := reach_col_step (j₂ := 4) 4 r0 (by decide) (by decide)
    have r2 := reach_col_step (j₂ := 2) 2 r5 (by decide) (by decide)
    have r6 := reach_col_step (j₂ := 6) 1 r7 (by decide) (by decide)
    have r1 := reach_col_step (j₂ := 1) 16 r2 (by decide) (by decide)
    fin_cases j <;> assumption
  have hconnB : (obsBipartiteGraph ex33EdgesB).Connected := by
    refine obsBipartiteGraph_connected_of_cols_reachable (by rw [obsRows_def]; decide) 3 fun j ↦ ?_
    have r3 : (obsBipartiteGraph ex33EdgesB).Reachable (Sum.inr 3) (Sum.inr 3) := .rfl
    have r2 := reach_col_step (j₂ := 2) 0 r3 (by decide) (by decide)
    have r7 := reach_col_step (j₂ := 7) 2 r3 (by decide) (by decide)
    have r6 := reach_col_step (j₂ := 6) 6 r3 (by decide) (by decide)
    have r0 := reach_col_step (j₂ := 0) 7 r6 (by decide) (by decide)
    have r5 := reach_col_step (j₂ := 5) 4 r0 (by decide) (by decide)
    have r4 := reach_col_step (j₂ := 4) 5 r7 (by decide) (by decide)
    have r1 := reach_col_step (j₂ := 1) 3 r4 (by decide) (by decide)
    fin_cases j <;> assumption
  have hconnC : (obsBipartiteGraph ex33EdgesC).Connected := by
    refine obsBipartiteGraph_connected_of_cols_reachable (by rw [obsRows_def]; decide) 0 fun j ↦ ?_
    have r0 : (obsBipartiteGraph ex33EdgesC).Reachable (Sum.inr 0) (Sum.inr 0) := .rfl
    have r1 := reach_col_step (j₂ := 1) 1 r0 (by decide) (by decide)
    have r2 := reach_col_step (j₂ := 2) 0 r0 (by decide) (by decide)
    have r4 := reach_col_step (j₂ := 4) 4 r2 (by decide) (by decide)
    have r3 := reach_col_step (j₂ := 3) 2 r4 (by decide) (by decide)
    fin_cases j <;> assumption
  have hconnD : (obsBipartiteGraph ex33EdgesD).Connected := by
    refine obsBipartiteGraph_connected_of_cols_reachable (by rw [obsRows_def]; decide) 0 fun j ↦ ?_
    have r0 : (obsBipartiteGraph ex33EdgesD).Reachable (Sum.inr 0) (Sum.inr 0) := .rfl
    have r1 := reach_col_step (j₂ := 1) 1 r0 (by decide) (by decide)
    have r2 := reach_col_step (j₂ := 2) 2 r0 (by decide) (by decide)
    fin_cases j <;> assumption
  obtain ⟨hresA, hextA, hstepA⟩ := step_allOnes_extractable_and_det (n := example33Dim) 5
    (by decide) (by decide) ex33RowsB hinjB (fun r j ↦ mkEx33A (r 0) (r 1) (r 2) (r 3) (r 4) j)
    (fun r j ↦ Prod.ext (funext fun s ↦ by rw [modeSplitEquiv_fst]; fin_cases s <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    ex33EdgesA example33Obs example33ObsB (by decide) rfl
    (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide) hconnA
  obtain ⟨hresB, hextB, hstepB⟩ := step_allOnes_extractable_and_det (n := example33DimB) 4
    (by decide) (by decide) ex33RowsC hinjC (fun r j ↦ mkEx33B (r 0) (r 1) (r 2) (r 3) j)
    (fun r j ↦ Prod.ext (funext fun s ↦ by rw [modeSplitEquiv_fst]; fin_cases s <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    ex33EdgesB example33ObsB example33ObsC (by decide) rfl
    (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide) hconnB
  obtain ⟨hresC, hextC, hstepC⟩ := step_allOnes_extractable_and_det (n := example33DimC) 3
    (by decide) (by decide) ex33RowsD hinjD (fun r j ↦ mkEx33C (r 0) (r 1) (r 2) j)
    (fun r j ↦ Prod.ext (funext fun s ↦ by rw [modeSplitEquiv_fst]; fin_cases s <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    ex33EdgesC example33ObsC example33ObsD (by decide) rfl
    (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide) hconnC
  obtain ⟨hresD, hextD, hstepD⟩ := step_allOnes_extractable_and_det (n := example33DimD) 2
    (by decide) (by decide) ex33RowsE hinjE (fun r j ↦ mkEx33D (r 0) (r 1) j)
    (fun r j ↦ Prod.ext (funext fun s ↦ by rw [modeSplitEquiv_fst]; fin_cases s <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    ex33EdgesD example33ObsD example33ObsE (by decide) rfl
    (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide) hconnD
  have hobsE_eq : orderTwoObs example33ObsE = {(0, 1), (1, 0), (1, 1)} := by
    ext ⟨i, j⟩; rw [mem_orderTwoObs]
    have hidx : orderTwoIdx (n := example33DimE) i j = mkEx33E i j := by
      funext t; fin_cases t <;> rfl
    rw [hidx]; fin_cases i <;> fin_cases j <;> decide
  have hextE : IsRankOneExtractable (orderTwoMatrix (outerProd (fun _ _ ↦ (1 : ℝ))))
      (orderTwoObs example33ObsE) := by
    refine isRankOneExtractable_of_connected_of_completable
      (fun p _ ↦ by rw [orderTwoMatrix_apply]; simp [outerProd_apply]) ?_
      (isMatrixRankOneCompletable_iff.mpr ⟨fun _ ↦ 1, fun _ ↦ 1,
        isMatrixRankOneCompletion_iff.mpr fun _ _ ↦ by
          rw [orderTwoMatrix_apply]; simp [outerProd_apply]⟩)
    rw [hobsE_eq]
    refine obsBipartiteGraph_connected_of_cols_reachable (by rw [obsRows_def]; decide) 1 fun j ↦ ?_
    fin_cases j
    · exact reach_col_step 1 .rfl (by decide) (by decide)
    · exact .rfl
  have hdetA : IsRankOneDeterminable example33Tensor example33Obs :=
    hstepA (hstepB (hstepC (hstepD (isRankOneDeterminable_two_iff.mpr (Or.inl hextE)))))
  have hfullA : ∀ t : Fin 6, IsModeFull example33Obs t := fun t ↦ by
    rw [isModeFull_iff]; intro c; fin_cases t <;> fin_cases c <;> decide
  exact ⟨hresA, hresB, hresC, hresD, hextA, hextB, hextC, hextD, hextE, hdetA,
    hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable hfullA (fun _ _ ↦ by simp) hdetA
      (isTensorRankOneCompletable_iff.mpr ⟨fun _ _ ↦ 1,
        isTensorRankOneCompletion_iff.mpr fun _ _ ↦ rfl⟩)⟩

/-- `(example33Tensor, example33Obs)` is rank-one determinable. -/
theorem isRankOneDeterminable_example33 :
    IsRankOneDeterminable example33Tensor example33Obs :=
  reshapeObsSet_example33_steps.2.2.2.2.2.2.2.2.2.1

end Example33

/-! ### 3. Example 3.6: Non-Determinable `3 × 3 × 4` Tensor with Unique Completion over `ℂ` and `ℝ`
-/

section Example36

/-- Dimension tuple `(3, 3, 4)` of the order-`3` tensor in Example 3.6. -/
@[expose] def example36Dim : Fin 3 → ℕ := ![3, 3, 4]
local instance instNeZeroExample36Dim (t : Fin 3) : NeZero (example36Dim t) :=
  ⟨by fin_cases t <;> decide⟩

/-- Multi-index constructor for `3 × 3 × 4` tensors in Example 3.6. -/
@[expose] def mkEx36Idx (i : Fin 3) (j : Fin 3) (l : Fin 4) : (t : Fin 3) → Fin (example36Dim t)
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => l

/-- Observation set `Ω` of `11` entries for Example 3.6 (`0`-based). -/
def example36Obs : Finset ((t : Fin 3) → Fin (example36Dim t)) :=
  {mkEx36Idx 0 0 0, mkEx36Idx 1 1 0, mkEx36Idx 2 2 0, mkEx36Idx 0 2 1, mkEx36Idx 1 0 1,
   mkEx36Idx 2 1 1, mkEx36Idx 0 1 2, mkEx36Idx 1 2 2, mkEx36Idx 2 0 2, mkEx36Idx 0 1 3,
   mkEx36Idx 1 0 3}

/-- Complex all-ones `3 × 3 × 4` tensor from Example 3.6. -/
def example36TensorC : ((t : Fin 3) → Fin (example36Dim t)) → ℂ := fun _ ↦ 1
/-- Real all-ones `3 × 3 × 4` tensor from Example 3.6. -/
def example36TensorR : ((t : Fin 3) → Fin (example36Dim t)) → ℝ := fun _ ↦ 1

/-- `example36Obs` is mode-full across all three modes `0, 1, 2`. -/
theorem isModeFull_example36Obs (t : Fin 3) : IsModeFull example36Obs t := by
  rw [isModeFull_iff]; intro c; fin_cases t <;> fin_cases c <;> decide

private def mkEx36S34 (a : Fin 3) (b : Fin 4) : (t : Fin 2) → Fin (dropModeDim example36Dim 0 t)
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b
private def mkEx36S34' (a : Fin 3) (b : Fin 4) : (t : Fin 2) → Fin (dropModeDim example36Dim 1 t)
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b
private def mkEx36S33 (a b : Fin 3) : (t : Fin 2) → Fin (dropModeDim example36Dim 2 t)
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b

/-- The minor solution subspaces of `(flatMatrix example36TensorR k, flatObs example36Obs k)` have
dimensions `3`, `3`, and `2` for `k = 0, 1, 2`, hence `(example36TensorR, example36Obs)` is not
rank-one determinable. -/
theorem not_isRankOneDeterminable_example36 :
    Module.finrank ℝ (extractableSolSubspace (flatMatrix example36TensorR 0)
        (flatObs example36Obs 0)) = 3 ∧
      Module.finrank ℝ (extractableSolSubspace (flatMatrix example36TensorR 1)
        (flatObs example36Obs 1)) = 3 ∧
      Module.finrank ℝ (extractableSolSubspace (flatMatrix example36TensorR 2)
        (flatObs example36Obs 2)) = 2 ∧
      ¬ IsRankOneDeterminable example36TensorR example36Obs := by
  have hu : IsTensorRankOneCompletion example36TensorR example36Obs (fun _ _ ↦ 1) :=
    isTensorRankOneCompletion_iff.mpr fun _ _ ↦ by simp [example36TensorR, outerProd_apply]
  have hnz : ∀ idx ∈ example36Obs, example36TensorR idx ≠ 0 := fun _ _ ↦ one_ne_zero
  let key34 {d' : Fin 2 → ℕ} (r : (t : Fin 2) → Fin (d' t)) : ℕ := (r 0).1 * 4 + (r 1).1
  let key33 (r : (t : Fin 2) → Fin (dropModeDim example36Dim 2 t)) : ℕ :=
    (r 0).1 * 3 + (r 1).1
  let rows0 : Fin 11 → (t : Fin 2) → Fin (dropModeDim example36Dim 0 t) :=
    ![mkEx36S34 0 0, mkEx36S34 0 1, mkEx36S34 0 2, mkEx36S34 0 3, mkEx36S34 1 0, mkEx36S34 1 1,
      mkEx36S34 1 2, mkEx36S34 1 3, mkEx36S34 2 0, mkEx36S34 2 1, mkEx36S34 2 2]
  let edges0 : Finset (Fin 11 × Fin (example36Dim 0)) :=
    {(0, 0), (4, 1), (8, 2), (9, 0), (1, 1), (5, 2), (6, 0), (10, 1), (2, 2), (7, 0), (3, 1)}
  have hinj0 : Function.Injective rows0 :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (key34 ∘ rows0)).injective.of_comp
  have hf0 := (finrank_flatObs_eq_ones_edges hu hnz 0 rows0 hinj0
    (fun r j ↦ mkEx36Idx j (r 0) (r 1))
    (fun r j ↦ Prod.ext (funext fun t ↦ by rw [modeSplitEquiv_fst]; fin_cases t <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    edges0 (by decide) (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide)).1
  have hc0 : Module.finrank ℝ (extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) edges0) = 3 :=
    finrank_ones_eq_of_components (by rw [obsRows_def]; decide)
      ![0, 1, 2, 1, 1, 2, 0, 0, 2, 0, 1] id (fun p hp ↦ by fin_cases hp <;> rfl)
      ![0, 1, 2] (by decide) (by decide)
  let rows1 : Fin 11 → (t : Fin 2) → Fin (dropModeDim example36Dim 1 t) :=
    ![mkEx36S34' 0 0, mkEx36S34' 0 1, mkEx36S34' 0 2, mkEx36S34' 0 3, mkEx36S34' 1 0,
      mkEx36S34' 1 1, mkEx36S34' 1 2, mkEx36S34' 1 3, mkEx36S34' 2 0, mkEx36S34' 2 1,
      mkEx36S34' 2 2]
  let edges1 : Finset (Fin 11 × Fin (example36Dim 1)) :=
    {(0, 0), (1, 2), (2, 1), (3, 1), (4, 1), (5, 0), (6, 2), (7, 0), (8, 2), (9, 1), (10, 0)}
  have hinj1 : Function.Injective rows1 :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (key34 ∘ rows1)).injective.of_comp
  have hf1 := (finrank_flatObs_eq_ones_edges hu hnz 1 rows1 hinj1
    (fun r j ↦ mkEx36Idx (r 0) j (r 1))
    (fun r j ↦ Prod.ext (funext fun t ↦ by rw [modeSplitEquiv_fst]; fin_cases t <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    edges1 (by decide) (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide)).1
  have hc1 : Module.finrank ℝ (extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) edges1) = 3 :=
    finrank_ones_eq_of_components (by rw [obsRows_def]; decide)
      ![0, 2, 1, 1, 1, 0, 2, 0, 2, 1, 0] id (fun p hp ↦ by fin_cases hp <;> rfl)
      ![0, 2, 1] (by decide) (by decide)
  let rows2 : Fin 9 → (t : Fin 2) → Fin (dropModeDim example36Dim 2 t) :=
    ![mkEx36S33 0 0, mkEx36S33 0 1, mkEx36S33 0 2, mkEx36S33 1 0, mkEx36S33 1 1, mkEx36S33 1 2,
      mkEx36S33 2 0, mkEx36S33 2 1, mkEx36S33 2 2]
  let edges2 : Finset (Fin 9 × Fin (example36Dim 2)) :=
    {(0, 0), (4, 0), (8, 0), (2, 1), (3, 1), (7, 1), (1, 2), (5, 2), (6, 2), (1, 3), (3, 3)}
  have hinj2 : Function.Injective rows2 :=
    (Fin.strictMono_iff_lt_succ.mpr (by decide) : StrictMono (key33 ∘ rows2)).injective.of_comp
  have hf2 := (finrank_flatObs_eq_ones_edges hu hnz 2 rows2 hinj2
    (fun r j ↦ mkEx36Idx (r 0) (r 1) j)
    (fun r j ↦ Prod.ext (funext fun t ↦ by rw [modeSplitEquiv_fst]; fin_cases t <;> rfl)
      (modeSplitEquiv_snd _ _ _))
    edges2 (by decide) (by rw [obsRows_def]; decide) (by rw [obsCols_def]; decide)).1
  have hc2 : Module.finrank ℝ (extractableSolSubspace (Matrix.of fun _ _ ↦ (1 : ℝ)) edges2) = 2 :=
    finrank_ones_eq_of_components (by rw [obsRows_def]; decide)
      ![0, 1, 1, 1, 0, 1, 1, 1, 0] (fun j ↦ if j = 0 then 0 else 1) (by decide) ![0, 3]
      (by decide) (by decide)
  refine ⟨hf0.trans hc0, hf1.trans hc1, hf2.trans hc2, fun hdet ↦ ?_⟩
  obtain ⟨k, hext, _⟩ := (isRankOneDeterminable_iff_exists_of_three_le (by decide)).mp hdet
  rw [isRankOneExtractable_iff] at hext
  have h0 := hf0.trans hc0; have h1 := hf1.trans hc1; have h2 := hf2.trans hc2
  fin_cases k
  · exact absurd (h0.symm.trans hext) (by decide)
  · exact absurd (h1.symm.trans hext) (by decide)
  · exact absurd (h2.symm.trans hext) (by decide)

/-- Over any field `K`, the all-ones `3 × 3 × 4` tensor on `example36Obs` has a unique rank-one
completion `(1, 1, 1) ⊗ (1, 1, 1) ⊗ (1, 1, 1, 1)` up to nonzero modewise scalar factors. -/
theorem hasUniqueTensorRankOneCompletion_example36_field {K : Type*} [Field K] :
    HasUniqueTensorRankOneCompletion
      (fun _ : (t : Fin 3) → Fin (example36Dim t) ↦ (1 : K)) example36Obs := by
  have hall_ones : ∀ {u : (t : Fin 3) → Fin (example36Dim t) → K},
      IsTensorRankOneCompletion (fun _ ↦ (1 : K)) example36Obs u →
        ∀ t : Fin 3, ∃ α : K, α ≠ 0 ∧ u t = α • (fun _ ↦ 1) := by
    intro u hu
    have heval : ∀ (i : Fin 3) (j : Fin 3) (l : Fin 4),
        mkEx36Idx i j l ∈ example36Obs → u 0 i * u 1 j * u 2 l = 1 := fun i j l hmem ↦ by
      have h := isTensorRankOneCompletion_iff.mp hu (mkEx36Idx i j l) hmem
      rw [outerProd_apply, Fin.prod_univ_three] at h; exact h.symm
    have h000 := heval 0 0 0 (by decide)
    have hα₀ : u 0 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (h000 ▸ one_ne_zero))
    have hα₁ : u 1 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (h000 ▸ one_ne_zero))
    let a : K := u 0 1 / u 0 0; let b : K := u 0 2 / u 0 0
    let c : K := u 1 1 / u 1 0; let d : K := u 1 2 / u 1 0
    let e : K := u 0 0 * u 1 0 * u 2 0; let f : K := u 0 0 * u 1 0 * u 2 1
    let g : K := u 0 0 * u 1 0 * u 2 2; let h : K := u 0 0 * u 1 0 * u 2 3
    have hnorm : ∀ (x y z : K),
        (x / u 0 0) * (y / u 1 0) * (u 0 0 * u 1 0 * z) = x * y * z := fun _ _ _ ↦ by
      field_simp [hα₀, hα₁]
    have he : e = 1 := h000
    have hac : a * c = 1 := by
      simpa [a, c, e, he] using (hnorm (u 0 1) (u 1 1) (u 2 0)).trans (heval 1 1 0 (by decide))
    have hbd : b * d = 1 := by
      simpa [b, d, e, he] using (hnorm (u 0 2) (u 1 2) (u 2 0)).trans (heval 2 2 0 (by decide))
    have hdf : d * f = 1 := by
      simpa [div_self hα₀, d, f] using
        (hnorm (u 0 0) (u 1 2) (u 2 1)).trans (heval 0 2 1 (by decide))
    have haf : a * f = 1 := by
      simpa [div_self hα₁, a, f] using
        (hnorm (u 0 1) (u 1 0) (u 2 1)).trans (heval 1 0 1 (by decide))
    have hbcf : b * c * f = 1 :=
      (hnorm (u 0 2) (u 1 1) (u 2 1)).trans (heval 2 1 1 (by decide))
    have hcg : c * g = 1 := by
      simpa [div_self hα₀, c, g] using
        (hnorm (u 0 0) (u 1 1) (u 2 2)).trans (heval 0 1 2 (by decide))
    have hadg : a * d * g = 1 :=
      (hnorm (u 0 1) (u 1 2) (u 2 2)).trans (heval 1 2 2 (by decide))
    have hbg : b * g = 1 := by
      simpa [div_self hα₁, b, g] using
        (hnorm (u 0 2) (u 1 0) (u 2 2)).trans (heval 2 0 2 (by decide))
    have hch : c * h = 1 := by
      simpa [div_self hα₀, c, h] using
        (hnorm (u 0 0) (u 1 1) (u 2 3)).trans (heval 0 1 3 (by decide))
    have hah : a * h = 1 := by
      simpa [div_self hα₁, a, h] using
        (hnorm (u 0 1) (u 1 0) (u 2 3)).trans (heval 1 0 3 (by decide))
    have ha_nz : a ≠ 0 := left_ne_zero_of_mul (hac ▸ one_ne_zero)
    have hf_nz : f ≠ 0 := right_ne_zero_of_mul (haf ▸ one_ne_zero)
    have hg_nz : g ≠ 0 := right_ne_zero_of_mul (hcg ▸ one_ne_zero)
    have hh_nz : h ≠ 0 := right_ne_zero_of_mul (hah ▸ one_ne_zero)
    have hda : d = a := mul_right_cancel₀ hf_nz (hdf.trans haf.symm)
    have hcb : c = b := mul_right_cancel₀ hg_nz (hcg.trans hbg.symm)
    have hca : c = a := mul_right_cancel₀ hh_nz (hch.trans hah.symm)
    have hcf : c = f := mul_left_cancel₀ ha_nz (hac.trans haf.symm)
    have hch_eq : c = h := mul_left_cancel₀ ha_nz (hac.trans hah.symm)
    have hba : b = a := hcb.symm.trans hca
    have hfa : f = a := hcf.symm.trans hca
    have hha : h = a := hch_eq.symm.trans hca
    have hfg : f = g := mul_left_cancel₀ (mul_ne_zero ha_nz ha_nz) <| by
      calc a * a * f = b * c * f := by rw [hba, hca]
        _ = a * d * g := hbcf.trans hadg.symm
        _ = a * a * g := by rw [hda]
    have ha1 : a = 1 := by
      have ha2 : a * a = 1 := by rwa [hca] at hac
      have ha3 : a * a * a = 1 := by rwa [hba, hca, hfa] at hbcf
      calc a = 1 * a := (one_mul a).symm
        _ = a * a * a := by rw [← ha2]
        _ = 1 := ha3
    have hb1 : b = 1 := hba.trans ha1; have hc1 : c = 1 := hca.trans ha1
    have hd1 : d = 1 := hda.trans ha1; have hf1 : f = 1 := hfa.trans ha1
    have hg1 : g = 1 := hfg.symm.trans hf1; have hh1 : h = 1 := hha.trans ha1
    have hu01 : u 0 1 = u 0 0 := (div_eq_one_iff_eq hα₀).mp ha1
    have hu02 : u 0 2 = u 0 0 := (div_eq_one_iff_eq hα₀).mp hb1
    have hu11 : u 1 1 = u 1 0 := (div_eq_one_iff_eq hα₁).mp hc1
    have hu12 : u 1 2 = u 1 0 := (div_eq_one_iff_eq hα₁).mp hd1
    have hα₀₁ : u 0 0 * u 1 0 ≠ 0 := mul_ne_zero hα₀ hα₁
    have hu20 : u 2 0 = (u 0 0 * u 1 0)⁻¹ := eq_inv_of_mul_eq_one_right he
    have hu21 : u 2 1 = (u 0 0 * u 1 0)⁻¹ := eq_inv_of_mul_eq_one_right hf1
    have hu22 : u 2 2 = (u 0 0 * u 1 0)⁻¹ := eq_inv_of_mul_eq_one_right hg1
    have hu23 : u 2 3 = (u 0 0 * u 1 0)⁻¹ := eq_inv_of_mul_eq_one_right hh1
    intro t; fin_cases t
    · refine ⟨u 0 0, hα₀, funext fun i ↦ ?_⟩
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, mul_one] <;>
        first | rfl | exact hu01 | exact hu02
    · refine ⟨u 1 0, hα₁, funext fun j ↦ ?_⟩
      fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul, mul_one] <;>
        first | rfl | exact hu11 | exact hu12
    · refine ⟨(u 0 0 * u 1 0)⁻¹, inv_ne_zero hα₀₁, funext fun l ↦ ?_⟩
      fin_cases l <;> simp only [Pi.smul_apply, smul_eq_mul, mul_one] <;>
        first | exact hu20 | exact hu21 | exact hu22 | exact hu23
  refine hasUniqueTensorRankOneCompletion_iff.mpr
    ⟨isTensorRankOneCompletable_iff.mpr ⟨fun _ _ ↦ 1,
      isTensorRankOneCompletion_iff.mpr fun _ _ ↦ by simp [outerProd_apply]⟩,
      fun u v hu hv t ↦ ?_⟩
  obtain ⟨α, hα, hu_eq⟩ := hall_ones hu t
  obtain ⟨β, hβ, hv_eq⟩ := hall_ones hv t
  exact ⟨α / β, div_ne_zero hα hβ, by rw [hu_eq, hv_eq, smul_smul, div_mul_cancel₀ _ hβ]⟩

/-- `(example36TensorC, example36Obs)` has a unique rank-one completion over `ℂ`. -/
theorem hasUniqueTensorRankOneCompletion_example36TensorC :
    HasUniqueTensorRankOneCompletion example36TensorC example36Obs :=
  hasUniqueTensorRankOneCompletion_example36_field

/-- `(example36TensorR, example36Obs)` has a unique rank-one completion over `ℝ`. -/
theorem hasUniqueTensorRankOneCompletion_example36TensorR :
    HasUniqueTensorRankOneCompletion example36TensorR example36Obs :=
  hasUniqueTensorRankOneCompletion_example36_field

end Example36

end Papers.arxiv_2604_23104
