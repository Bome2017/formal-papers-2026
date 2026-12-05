module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import Papers.arxiv_2610_09810.FunctionSpace

/-!
# Function Space Representations and Oscillation Criteria for `FIN(ℱ)`

This module formalizes the bounded-function (`B(K_ℱ)`) and supremum-metric continuous-function
(`BC(K_ℱ, d_∞)`) representations and oscillation relative-compactness criteria for `FIN(ℱ)`
(`CombFin ℱ`) from Sections 5.1–5.2 of Jacek Gulgowski and Paweł Sawicki,
*Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`).

## Main declarations

* **Function space representations of `CombFin ℱ` (§5.1, Lems. 5–6)**: `combFinToLInftyRepr`,
  `combFinRangeLInftyLIE`, `reprSpaceUnif`, `reprSpaceToUnifEquiv`, `reprEvalUnif`,
  `continuous_reprEvalUnif`, `combFinToUnifBCF`, and `combFinRangeUnifBCFLIE`.
* **Oscillation criteria for `CombFin ℱ` (§5.2, Thm. 10, Rems. 8–9)**:
  `isCompact_closure_combFin_iff_finite_cover_osc`, `isBounded_reprEval_of_isBounded_combFin`,
  `exists_unbounded_combFin_forall_reprEval_isBounded`, and
  `isCompact_closure_combFin_iff_unif_open_cover_osc`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Sections 5.1–5.2
  (lines 563–665, excluding Theorem 9 in `Compactness.lean`): Lemma 5 (`fin:fun:representation`),
  Lemma 6 (`fin:cont:function:space`), Theorem 10 (`th:compact:b`), Remark 8, and Remark 9.

## Formalization Notes

* Remark 8 (line 656): pointwise boundedness of `{Φ(a)(η) | a ∈ A}` at every `η ∈ reprSpace ℱ` is
  equivalent to coordinatewise boundedness rather than norm boundedness in `CombFin ℱ`
  (`exists_unbounded_combFin_forall_reprEval_isBounded`).
-/

public section

open Filter Topology Set Bornology Function
open scoped ENNReal NNReal BoundedContinuousFunction Uniformity SetRel

namespace Papers.arxiv_2610_09810

private theorem isCompact_closure_iff_of_isometry {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [CompleteSpace E] (f : E → F) (hf : Isometry f) (A : Set E) :
    IsCompact (closure A) ↔ IsCompact (closure (f '' A)) := by
  have hemb := hf.isClosedEmbedding
  rw [hemb.closure_image_eq]; exact hemb.isCompact_iff

private theorem bdd_and_open_osc_image_iff {E F K : Type*} [TopologicalSpace K] (f : E → F)
    (evalF : F → K → ℝ) (evalE : E → K → ℝ) (heval : ∀ a ξ, evalF (f a) ξ = evalE a ξ)
    (A : Set E) :
    ((∀ η : K, Bornology.IsBounded ((fun g : F ↦ evalF g η) '' (f '' A))) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set K), (∀ i, IsOpen (U i)) ∧
          (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ g ∈ f '' A, |evalF g ξ - evalF g η| < ε) ↔
      (∀ η : K, Bornology.IsBounded ((fun a : E ↦ evalE a η) '' A)) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set K), (∀ i, IsOpen (U i)) ∧
          (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ a ∈ A, |evalE a ξ - evalE a η| < ε := by
  refine and_congr (forall_congr' fun η ↦ ?_)
    (forall₂_congr fun ε _ ↦ exists_congr fun N ↦ exists_congr fun U ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall_congr' fun i ↦ forall₂_congr fun ξ _ ↦ forall₂_congr fun η _ ↦ ?_)
  · have himg : (fun g : F ↦ evalF g η) '' (f '' A) = (fun a : E ↦ evalE a η) '' A := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨a, ha, (heval a η).symm.trans hy⟩,
        fun ⟨a, ha, hy⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, (heval a η).trans hy⟩⟩
    rw [himg]
  · refine ⟨fun h a ha ↦ ?_, fun h g ⟨a, ha, hfa⟩ ↦ ?_⟩
    · simpa only [heval] using h (f a) ⟨a, ha, rfl⟩
    · subst hfa; simpa only [heval] using h a ha


private theorem exists_unbounded_seq_of_single_witness {E : Type*} [NormedAddCommGroup E]
    (ℱ : CoveringFamily) (emb : E → ℕ → ℝ) (single : ℕ → ℝ → E)
    (hsingle_apply : ∀ k c n, emb (single k c) n = if n = k then c else 0)
    (hcoord_le : ∀ (x : E) (k : ℕ), ‖emb x k‖ ≤ ‖x‖) :
    ∃ A : Set E, A.Nonempty ∧
      (∀ η : reprSpace ℱ, Bornology.IsBounded ((fun a : E ↦ reprEval ℱ (emb a) η) '' A)) ∧
      ¬ Bornology.IsBounded A := by
  let A : Set E := Set.range fun k : ℕ ↦ single k (k + 1 : ℝ)
  refine ⟨A, ⟨single 0 1, 0, by norm_num⟩, ?_, ?_⟩
  · have hS (n : ℕ) : Bornology.IsBounded ((fun a : ℕ → ℝ ↦ a n) '' (emb '' A)) := by
      refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := n + 1) |>.subset ?_
      rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      change |emb (single k (↑k + 1)) n| ≤ ↑n + 1
      rw [hsingle_apply]; split_ifs with hnk
      · subst hnk; rw [abs_of_pos (by positivity)]
      · rw [abs_zero]; positivity
    have hpt := forall_isBounded_reprEval_iff_coord_bounded (ℱ := ℱ).2 hS
    intro η
    rw [show (fun a : E ↦ reprEval ℱ (emb a) η) '' A =
        (fun a : ℕ → ℝ ↦ reprEval ℱ a η) '' (emb '' A) by rw [← Set.image_comp]; rfl]
    exact hpt η
  · intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let k : ℕ := Nat.ceil (max R 0) + 1
    have hmem : single k (k + 1 : ℝ) ∈ Metric.closedBall (0 : E) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hge : (k + 1 : ℝ) ≤ ‖single k (k + 1 : ℝ)‖ := by
      have h1 := hcoord_le (single k (k + 1 : ℝ)) k
      rwa [hsingle_apply, ite_eq_left rfl, Real.norm_of_nonneg (by positivity)] at h1
    have hceil : max R 0 ≤ Nat.ceil (max R 0) := Nat.le_ceil _
    have hRle : R ≤ max R 0 := le_max_left R 0
    have hk_eq : (k : ℝ) = (Nat.ceil (max R 0) : ℝ) + 1 := by dsimp [k]; push_cast; rfl
    linarith


/-! ### Representations and oscillation criteria for `CombFin ℱ` -/

section FinRepresentation

private theorem memℓp_infty_reprEval {ℱ : CoveringFamily} (a : CombFin ℱ) :
    Memℓp (fun ξ : reprSpace ℱ ↦ reprEval ℱ a ξ) ∞ := by
  refine memℓp_infty ⟨‖a‖, Set.forall_mem_range.2 fun ξ ↦ ?_⟩
  rw [Real.norm_eq_abs, CombFin.norm_def]; exact abs_reprEval_le_combNorm a.memCombFin' ξ

/-- Isometric linear embedding `CombFin ℱ →ₗᵢ[ℝ] lp (fun _ : reprSpace ℱ ↦ ℝ) ∞` representing
`FIN(ℱ)` in `B(K_ℱ)`. -/
noncomputable def combFinToLInftyRepr (ℱ : CoveringFamily) :
    CombFin ℱ →ₗᵢ[ℝ] lp (fun _ : reprSpace ℱ ↦ ℝ) ∞ where
  toFun a := ⟨fun ξ ↦ reprEval ℱ a ξ, memℓp_infty_reprEval a⟩
  map_add' a b := lp.ext (funext fun ξ ↦ reprEval_add ℱ a b ξ)
  map_smul' c a := lp.ext (funext fun ξ ↦ reprEval_smul ℱ c a ξ)
  norm_map' a := by
    let f : lp (fun _ : reprSpace ℱ ↦ ℝ) ∞ := ⟨fun ξ ↦ reprEval ℱ a ξ, memℓp_infty_reprEval a⟩
    refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg a) fun ξ ↦
      (Real.norm_eq_abs _).symm ▸ (CombFin.norm_def a).symm ▸
        abs_reprEval_le_combNorm a.memCombFin' ξ) ?_
    rw [CombFin.norm_def]
    exact combNorm_le_of_forall_abs_reprEval_le a.memCombFin' (norm_nonneg f) fun ξ ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f ξ

@[simp] theorem combFinToLInftyRepr_apply (ℱ : CoveringFamily) (a : CombFin ℱ)
    (ξ : reprSpace ℱ) : combFinToLInftyRepr ℱ a ξ = reprEval ℱ a ξ := by rfl

/-- Linear isometric equivalence between `CombFin ℱ` and its range in `ℓ^∞(reprSpace ℱ, ℝ)`. -/
noncomputable def combFinRangeLInftyLIE (ℱ : CoveringFamily) :
    CombFin ℱ ≃ₗᵢ[ℝ] LinearMap.range (combFinToLInftyRepr ℱ).toLinearMap :=
  (combFinToLInftyRepr ℱ).equivRange

@[simp] theorem combFinRangeLInftyLIE_apply_coe (ℱ : CoveringFamily) (a : CombFin ℱ) :
    (combFinRangeLInftyLIE ℱ a : lp (fun _ : reprSpace ℱ ↦ ℝ) ∞) = combFinToLInftyRepr ℱ a := by
  rfl

/-- The representation space `K_ℱ` viewed as a subset of `ℓ^∞(ℕ, ℝ)` so it inherits the supremum
metric `d_∞(ξ, η) = sup_n |ξ_n - η_n|`. -/
@[expose] def reprSpaceUnif (ℱ : CoveringFamily) : Set (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  {ξ : lp (fun _ : ℕ ↦ ℝ) ∞ | (ξ : ℕ → ℝ) ∈ reprSpace ℱ}

theorem reprSpaceUnif_def (ℱ : CoveringFamily) :
    reprSpaceUnif ℱ = {ξ : lp (fun _ : ℕ ↦ ℝ) ∞ | (ξ : ℕ → ℝ) ∈ reprSpace ℱ} := rfl

@[simp, grind =]
theorem mem_reprSpaceUnif_iff {ℱ : CoveringFamily} {ξ : lp (fun _ : ℕ ↦ ℝ) ∞} :
    ξ ∈ reprSpaceUnif ℱ ↔ (ξ : ℕ → ℝ) ∈ reprSpace ℱ := Iff.rfl

/-- Canonical bijection `reprSpace ℱ ≃ reprSpaceUnif ℱ` transferring sequences in `K_ℱ` to `ℓ^∞`. -/
noncomputable def reprSpaceToUnifEquiv (ℱ : CoveringFamily) :
    reprSpace ℱ ≃ reprSpaceUnif ℱ where
  toFun ξ := ⟨⟨ξ.1, (memℓp_infty_of_mem_reprSpace ξ.2).1⟩, mem_reprSpaceUnif_iff.2 ξ.2⟩
  invFun ξ := ⟨(ξ.1 : ℕ → ℝ), mem_reprSpaceUnif_iff.1 ξ.2⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp]
theorem reprSpaceToUnifEquiv_apply_coe (ℱ : CoveringFamily) (ξ : reprSpace ℱ) (n : ℕ) :
    ((reprSpaceToUnifEquiv ℱ ξ : lp (fun _ : ℕ ↦ ℝ) ∞) : ℕ → ℝ) n = ξ.1 n := by rfl

@[simp]
theorem reprSpaceToUnifEquiv_symm_apply_coe (ℱ : CoveringFamily) (ξ : reprSpaceUnif ℱ) (n : ℕ) :
    ((reprSpaceToUnifEquiv ℱ).symm ξ : ℕ → ℝ) n = (ξ.1 : ℕ → ℝ) n := by rfl

/-- The supremum metric on `reprSpaceUnif ℱ` satisfies `dist (e ξ) (e η) = ⨆ n, |ξ n - η n|`. -/
theorem dist_reprSpaceToUnifEquiv (ℱ : CoveringFamily) (ξ η : reprSpace ℱ) :
    dist (reprSpaceToUnifEquiv ℱ ξ) (reprSpaceToUnifEquiv ℱ η) =
      ⨆ n : ℕ, |ξ.1 n - η.1 n| := by
  change dist (⟨ξ.1, (memℓp_infty_of_mem_reprSpace ξ.2).1⟩ : lp (fun _ : ℕ ↦ ℝ) ∞)
      ⟨η.1, (memℓp_infty_of_mem_reprSpace η.2).1⟩ = ⨆ n : ℕ, |ξ.1 n - η.1 n|
  rw [dist_eq_norm, lp.norm_eq_ciSup]; simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

/-- Pairing evaluation `Φ(a)` on `reprSpaceUnif ℱ`. -/
noncomputable def reprEvalUnif (ℱ : CoveringFamily) (a : ℕ → ℝ) (ξ : reprSpaceUnif ℱ) : ℝ :=
  reprEval ℱ a ((reprSpaceToUnifEquiv ℱ).symm ξ)

theorem reprEvalUnif_def (ℱ : CoveringFamily) (a : ℕ → ℝ) (ξ : reprSpaceUnif ℱ) :
    reprEvalUnif ℱ a ξ = reprEval ℱ a ((reprSpaceToUnifEquiv ℱ).symm ξ) := by rfl

@[simp]
theorem reprEvalUnif_reprSpaceToUnifEquiv (ℱ : CoveringFamily) (a : ℕ → ℝ) (ξ : reprSpace ℱ) :
    reprEvalUnif ℱ a (reprSpaceToUnifEquiv ℱ ξ) = reprEval ℱ a ξ := by rfl

@[simp] theorem reprEvalUnif_zero (ℱ : CoveringFamily) (ξ : reprSpaceUnif ℱ) :
    reprEvalUnif ℱ 0 ξ = 0 := reprEval_zero ℱ _

/-- Additivity of `reprEvalUnif ℱ` in the sequence argument. -/
theorem reprEvalUnif_add (ℱ : CoveringFamily) (a b : ℕ → ℝ) (ξ : reprSpaceUnif ℱ) :
    reprEvalUnif ℱ (a + b) ξ = reprEvalUnif ℱ a ξ + reprEvalUnif ℱ b ξ := reprEval_add ℱ a b _

/-- Subtractivity of `reprEvalUnif ℱ` in the sequence argument. -/
theorem reprEvalUnif_sub (ℱ : CoveringFamily) (a b : ℕ → ℝ) (ξ : reprSpaceUnif ℱ) :
    reprEvalUnif ℱ (a - b) ξ = reprEvalUnif ℱ a ξ - reprEvalUnif ℱ b ξ := reprEval_sub ℱ a b _

/-- Scalar homogeneity of `reprEvalUnif ℱ` in the sequence argument. -/
theorem reprEvalUnif_smul (ℱ : CoveringFamily) (c : ℝ) (a : ℕ → ℝ) (ξ : reprSpaceUnif ℱ) :
    reprEvalUnif ℱ (c • a) ξ = c * reprEvalUnif ℱ a ξ := reprEval_smul ℱ c a _

/-- For every `a : CombFin ℱ`, `reprEvalUnif ℱ a` is continuous with respect to the supremum
metric `d_∞` on `reprSpaceUnif ℱ` (guarding `a = 0` via `‖a‖ + 1 > 0`). -/
theorem continuous_reprEvalUnif (ℱ : CoveringFamily) (a : CombFin ℱ) :
    Continuous (reprEvalUnif ℱ a) := by
  rw [Metric.continuous_iff]; intro ξ₀ ε hε
  let ξ₀' : reprSpace ℱ := (reprSpaceToUnifEquiv ℱ).symm ξ₀
  let S₀ : Finset ℕ := (ℱ.finite_of_mem ξ₀'.2.2).toFinset
  let δ : ℝ := min ((1 / 4 : ℝ) ^ (S₀.sup id + 1)) (ε / (‖a‖ + 1))
  refine ⟨δ, lt_min (by positivity) (div_pos hε (by positivity)), fun ξ hξdist ↦ ?_⟩
  let ξ' : reprSpace ℱ := (reprSpaceToUnifEquiv ℱ).symm ξ
  let S : Finset ℕ := (ℱ.finite_of_mem ξ'.2.2).toFinset
  have hcoord (k : ℕ) : |ξ'.1 k - ξ₀'.1 k| < δ := by
    have h1 : dist (ξ.1 k) (ξ₀.1 k) ≤ dist ξ.1 ξ₀.1 :=
      (lp.lipschitzWith_one_eval ∞ k).dist_le_mul ξ.1 ξ₀.1 |>.trans_eq (one_mul _)
    rw [Real.dist_eq] at h1; exact h1.trans_lt hξdist
  have hagree (k : ℕ) (hk : k ∈ S₀) : ξ'.1 k = ξ₀'.1 k := by
    by_contra hne
    have hsep := inv_four_pow_le_dist_of_mem_dyadicGrid
      (mem_tildeK_iff.1 ξ'.2.1 k) (mem_tildeK_iff.1 ξ₀'.2.1 k) hne
    have hpow : (1 / 4 : ℝ) ^ (S₀.sup id + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.add_le_add_right (Finset.le_sup (f := id) hk) 1)
    linarith [(hcoord k).trans_le (min_le_left _ _)]
  have hsum_diff : reprEvalUnif ℱ a ξ - reprEvalUnif ℱ a ξ₀ =
      ∑ k ∈ S ∪ S₀, a k * (ξ'.1 k - ξ₀'.1 k) := by
    rw [reprEvalUnif_def, reprEvalUnif_def,
      reprEval_eq_sum_of_support_subset a ξ' (s := S ∪ S₀) (fun k hk ↦
        Finset.mem_coe.2 (Finset.mem_union_left _ ((ℱ.finite_of_mem ξ'.2.2).mem_toFinset.2 hk))),
      reprEval_eq_sum_of_support_subset a ξ₀' (s := S ∪ S₀) (fun k hk ↦
        Finset.mem_coe.2 (Finset.mem_union_right _ ((ℱ.finite_of_mem ξ₀'.2.2).mem_toFinset.2 hk))),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hξ₀_zero (k : ℕ) (hk : k ∈ S \ S₀) : ξ₀'.1 k = 0 := by
    by_contra hne; exact (Finset.mem_sdiff.1 hk).2 ((ℱ.finite_of_mem ξ₀'.2.2).mem_toFinset.2 hne)
  have hsub_sdiff : ∑ k ∈ S ∪ S₀, a k * (ξ'.1 k - ξ₀'.1 k) = ∑ k ∈ S \ S₀, a k * ξ'.1 k := by
    rw [← Finset.sum_sdiff (Finset.subset_union_right (s₁ := S) (s₂ := S₀)),
      Finset.sum_eq_zero (s := S₀) (fun k hk ↦ by rw [hagree k hk, sub_self, mul_zero]),
      add_zero, show (S ∪ S₀) \ S₀ = S \ S₀ from by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hξ₀_zero k hk, sub_zero]
  have hsum_abs_le : ∑ k ∈ S \ S₀, |a k| ≤ ‖a‖ :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ abs_nonneg _).trans
      ((finset_sum_abs_le_combNorm a.memCombFin' ξ'.2.2).trans_eq (CombFin.norm_def a).symm)
  rw [Real.dist_eq, hsum_diff, hsub_sdiff]
  calc |∑ k ∈ S \ S₀, a k * ξ'.1 k|
      ≤ ∑ k ∈ S \ S₀, |a k * ξ'.1 k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S \ S₀, |a k| * (ε / (‖a‖ + 1)) := Finset.sum_le_sum fun k hk ↦ by
        have hc : |ξ'.1 k| < ε / (‖a‖ + 1) := by
          have h := (hcoord k).trans_le (min_le_right _ _); rwa [hξ₀_zero k hk, sub_zero] at h
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc.le (abs_nonneg _)
    _ = (∑ k ∈ S \ S₀, |a k|) * (ε / (‖a‖ + 1)) := (Finset.sum_mul _ _ _).symm
    _ ≤ ‖a‖ * (ε / (‖a‖ + 1)) := mul_le_mul_of_nonneg_right hsum_abs_le (by positivity)
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg a]

/-- Isometric linear embedding `CombFin ℱ →ₗᵢ[ℝ] (reprSpaceUnif ℱ →ᵇ ℝ)` with the supremum
metric `d_∞` on `reprSpaceUnif ℱ`. -/
noncomputable def combFinToUnifBCF (ℱ : CoveringFamily) :
    CombFin ℱ →ₗᵢ[ℝ] (reprSpaceUnif ℱ →ᵇ ℝ) where
  toFun a := BoundedContinuousFunction.ofNormedAddCommGroup (reprEvalUnif ℱ a)
    (continuous_reprEvalUnif ℱ a) ‖a‖ fun ξ ↦
      (Real.norm_eq_abs _).symm ▸ (CombFin.norm_def a).symm ▸
        abs_reprEval_le_combNorm a.memCombFin' _
  map_add' a b := by ext ξ; exact reprEvalUnif_add ℱ a b ξ
  map_smul' c a := by ext ξ; exact reprEvalUnif_smul ℱ c a ξ
  norm_map' a := by
    let f : reprSpaceUnif ℱ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (reprEvalUnif ℱ a) (continuous_reprEvalUnif ℱ a) ‖a‖ fun ξ ↦
        (Real.norm_eq_abs _).symm ▸ (CombFin.norm_def a).symm ▸
          abs_reprEval_le_combNorm a.memCombFin' _
    refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg a)).2 fun ξ ↦
      (Real.norm_eq_abs _).symm ▸ (CombFin.norm_def a).symm ▸
        abs_reprEval_le_combNorm a.memCombFin' _) ?_
    rw [CombFin.norm_def]
    exact combNorm_le_of_forall_abs_reprEval_le a.memCombFin' (norm_nonneg f) fun ξ ↦
      BoundedContinuousFunction.norm_coe_le_norm f (reprSpaceToUnifEquiv ℱ ξ)

@[simp] theorem combFinToUnifBCF_apply (ℱ : CoveringFamily) (a : CombFin ℱ)
    (ξ : reprSpaceUnif ℱ) : combFinToUnifBCF ℱ a ξ = reprEvalUnif ℱ a ξ := by rfl

/-- Linear isometric equivalence between `CombFin ℱ` and its range in `reprSpaceUnif ℱ →ᵇ ℝ`. -/
noncomputable def combFinRangeUnifBCFLIE (ℱ : CoveringFamily) :
    CombFin ℱ ≃ₗᵢ[ℝ] LinearMap.range (combFinToUnifBCF ℱ).toLinearMap :=
  (combFinToUnifBCF ℱ).equivRange

@[simp] theorem combFinRangeUnifBCFLIE_apply_coe (ℱ : CoveringFamily) (a : CombFin ℱ) :
    (combFinRangeUnifBCFLIE ℱ a : reprSpaceUnif ℱ →ᵇ ℝ) = combFinToUnifBCF ℱ a := by rfl

/-- Finite-cover oscillation criterion for relative compactness in `CombFin ℱ` via
`combFinToLInftyRepr ℱ` and `lp.isCompact_closure_top_iff_finite_cover_osc`. -/
theorem isCompact_closure_combFin_iff_finite_cover_osc {ℱ : CoveringFamily}
    {A : Set (CombFin ℱ)} :
    IsCompact (closure A) ↔
      (∀ η : reprSpace ℱ, Bornology.IsBounded ((fun a : CombFin ℱ ↦ reprEval ℱ a η) '' A)) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set (reprSpace ℱ)), (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ a ∈ A, |reprEval ℱ a ξ - reprEval ℱ a η| < ε := by
  rw [isCompact_closure_iff_of_isometry (combFinToLInftyRepr ℱ) (combFinToLInftyRepr ℱ).isometry A,
    lp.isCompact_closure_top_iff_finite_cover_osc]
  refine and_congr (forall_congr' fun η ↦ ?_)
    (forall₂_congr fun ε _ ↦ exists_congr fun N ↦ exists_congr fun U ↦
      and_congr_right fun _ ↦
        forall_congr' fun i ↦ forall₂_congr fun ξ _ ↦ forall₂_congr fun η _ ↦ ?_)
  · rw [← Set.image_comp]; rfl
  · refine ⟨fun h a ha ↦ ?_, fun h g ⟨a, ha, hfa⟩ ↦ ?_⟩
    · simpa only [combFinToLInftyRepr_apply] using h (combFinToLInftyRepr ℱ a) ⟨a, ha, rfl⟩
    · subst hfa; simpa only [combFinToLInftyRepr_apply] using h a ha

/-- Every norm-bounded subset `A ⊆ CombFin ℱ` is pointwise bounded under `reprEval ℱ` at every
`η : reprSpace ℱ`. -/
theorem isBounded_reprEval_of_isBounded_combFin {ℱ : CoveringFamily} {A : Set (CombFin ℱ)}
    (hA : Bornology.IsBounded A) (η : reprSpace ℱ) :
    Bornology.IsBounded ((fun a : CombFin ℱ ↦ reprEval ℱ a η) '' A) :=
  (LipschitzWith.mk_one fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, ← reprEval_sub ℱ a b η, CombFin.norm_def]
    exact abs_reprEval_le_combNorm (a - b).memCombFin' η).isBounded_image hA

private noncomputable def combFinSingle (ℱ : CoveringFamily) (k : ℕ) (c : ℝ) : CombFin ℱ :=
  combExhToCombFinLI ℱ (combExhSingle ℱ k c)

private theorem combFinSingle_apply (ℱ : CoveringFamily) (k : ℕ) (c : ℝ) (n : ℕ) :
    combFinSingle ℱ k c n = if n = k then c else 0 :=
  (combExhToCombFinLI_apply ℱ (combExhSingle ℱ k c) n).trans (combExhSingle_apply ℱ k c n)

/-- Counterexample showing pointwise boundedness on `reprSpace ℱ` does not imply norm boundedness
in `CombFin ℱ`: for every covering family `ℱ`, `{(k + 1) • e_k | k ∈ ℕ}` is pointwise bounded at
every `η : reprSpace ℱ` yet unbounded in norm. -/
theorem exists_unbounded_combFin_forall_reprEval_isBounded (ℱ : CoveringFamily) :
    ∃ A : Set (CombFin ℱ),
      A.Nonempty ∧
        (∀ η : reprSpace ℱ, Bornology.IsBounded ((fun a : CombFin ℱ ↦ reprEval ℱ a η) '' A)) ∧
        ¬ Bornology.IsBounded A :=
  exists_unbounded_seq_of_single_witness ℱ (fun x : CombFin ℱ ↦ (x : ℕ → ℝ)) (combFinSingle ℱ)
    (combFinSingle_apply ℱ) fun x k ↦ CombFin.coord_norm_le_norm x k

/-- Open-cover oscillation criterion in `(reprSpaceUnif ℱ, d_∞)` for relative compactness in
`CombFin ℱ` via `combFinToUnifBCF ℱ` and
`BoundedContinuousFunction.isCompact_closure_iff_open_cover_osc`. -/
theorem isCompact_closure_combFin_iff_unif_open_cover_osc {ℱ : CoveringFamily}
    {A : Set (CombFin ℱ)} :
    IsCompact (closure A) ↔
      (∀ η : reprSpaceUnif ℱ,
          Bornology.IsBounded ((fun a : CombFin ℱ ↦ reprEvalUnif ℱ a η) '' A)) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set (reprSpaceUnif ℱ)), (∀ i, IsOpen (U i)) ∧
          (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ a ∈ A,
            |reprEvalUnif ℱ a ξ - reprEvalUnif ℱ a η| < ε := by
  rw [isCompact_closure_iff_of_isometry (combFinToUnifBCF ℱ) (combFinToUnifBCF ℱ).isometry A,
    BoundedContinuousFunction.isCompact_closure_iff_open_cover_osc]
  exact bdd_and_open_osc_image_iff (combFinToUnifBCF ℱ) (fun f ξ ↦ f ξ)
    (fun a ξ ↦ reprEvalUnif ℱ a ξ) (fun a ξ ↦ combFinToUnifBCF_apply ℱ a ξ) A

end FinRepresentation


end Papers.arxiv_2610_09810
