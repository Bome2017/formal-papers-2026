module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Del Grande, Christoph Brune,
   Marcello Carioni, "A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural
   Networks", arXiv:2603.17785, https://arxiv.org/abs/2603.17785. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2603_17785.ReLUDualRegions

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Combinatorial Upper Bounds on Dual Regions and Extreme Points

Formalizes the combinatorial cardinality bounds of Sections 3.1–3.2 of *A Dual Certificate Approach
to Sparsity in Infinite-Width Shallow Neural Networks* (`arXiv:2603.17785`): Cover's upper bound
`Ξ(n, d)` on central hyperplane arrangements (Section 3.1), the sharp bound
`|{w ∈ 𝕊^{d-1} | |η(w)| = 1}| ≤ |Θ| ≤ Ξ(n, d)`, Lemma `lem:crudebound`, the rough bound `3^n`
(`eq:roughbound`), and Remark `rem:betterbound` (`2^n` for `n ≤ d`, `3^n`, and `2 n^d` for `d ≤ n`).

## Main declarations

- **Cover's bound**: `coverCount`, `coverCount_succ_succ`, `coverCount_mono_left`,
  `coverCount_mono_right`, `coverCount_le_two_pow`, `coverCount_eq_two_pow_of_le`,
  `coverCount_eq_two_pow_iff`, `coverCount_le_two_mul_pow`, `subspaceSignPatterns`,
  `ncard_subspaceSignPatterns_le_coverCount`, `card_nonemptyDualRegions_le_coverCount`.
- **Extreme-point bounds**: `card_extremeSet_le_card_nonemptyDualRegions`,
  `card_extremeSet_le_coverCount`, `crudeBound`, `coverCount_le_crudeBound`,
  `crudeBound_le_sup_choose_mul_two_pow`, `crudeBound_le_three_pow`, `crudeBound_le_two_mul_pow`,
  `card_extremeSet_le_crudeBound`, `card_extremeSet_le_crudeBound_hard`,
  `card_extremeSet_le_crudeBound_soft`, `card_extremeSet_le_three_pow`,
  `card_radonSupport_le_coverCount_of_mem_tvSubdiff`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.17785`, Sections 3.1–3.2).
- Section 3.1 (Cover's bound, `2^n` iff `n ≤ d`, `O(n^d)` for `n > d`) — `coverCount`,
  `card_nonemptyDualRegions_le_coverCount`, `coverCount_eq_two_pow_iff`,
  `coverCount_le_two_mul_pow`.
- Equation `eq:roughbound` — `card_extremeSet_le_three_pow`.
- Lemma `lem:crudebound` — `crudeBound`, `card_extremeSet_le_coverCount`,
  `card_extremeSet_le_crudeBound`, `card_extremeSet_le_crudeBound_hard`,
  `card_extremeSet_le_crudeBound_soft`.
- Remark `rem:betterbound` — `coverCount_le_two_pow`, `crudeBound_le_sup_choose_mul_two_pow`,
  `crudeBound_le_three_pow`, `crudeBound_le_two_mul_pow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_17785

section CoverCount

/-- Cover's central hyperplane arrangement bound `Ξ(n, d)`: `Ξ(0, d) = 1` and
`Ξ(n, d) = 2 ∑_{k=0}^{d-1} C(n - 1, k)` for `n ≥ 1`. -/
def coverCount (n d : ℕ) : ℕ :=
  if n = 0 then 1 else 2 * ∑ k ∈ Finset.range d, Nat.choose (n - 1) k

theorem coverCount_def (n d : ℕ) :
    coverCount n d = if n = 0 then 1 else 2 * ∑ k ∈ Finset.range d, Nat.choose (n - 1) k := by
  rw [coverCount]

@[simp]
theorem coverCount_zero_left (d : ℕ) : coverCount 0 d = 1 := by simp [coverCount_def]

@[simp]
theorem coverCount_succ_zero (n : ℕ) : coverCount (n + 1) 0 = 0 := by simp [coverCount_def]

theorem coverCount_succ (n d : ℕ) :
    coverCount (n + 1) d = 2 * ∑ k ∈ Finset.range d, Nat.choose n k := by
  simp [coverCount_def]

/-- Pascal-type deletion-restriction recurrence `Ξ(n + 1, d + 1) = Ξ(n, d + 1) + Ξ(n, d)`. -/
theorem coverCount_succ_succ (n d : ℕ) :
    coverCount (n + 1) (d + 1) = coverCount n (d + 1) + coverCount n d := by
  cases n with
  | zero => simp [coverCount_succ, Finset.sum_range_succ']
  | succ m =>
    rw [coverCount_succ, coverCount_succ, coverCount_succ, ← mul_add]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun k ↦ Nat.choose m k)]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Finset.sum_add_distrib]
    ring

theorem coverCount_mono_right (n : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    coverCount n d₁ ≤ coverCount n d₂ := by
  rw [coverCount_def, coverCount_def]
  split_ifs
  · exact le_rfl
  · exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.range_mono h))

theorem coverCount_mono_left {n₁ n₂ d : ℕ} (hn : n₁ ≤ n₂) (hd : 1 ≤ d) :
    coverCount n₁ d ≤ coverCount n₂ d := by
  cases d with
  | zero => omega
  | succ d' =>
    induction hn with
    | refl => exact le_rfl
    | @step m _ ih => rw [coverCount_succ_succ]; omega

/-- When `n ≤ d`, Cover's bound attains `Ξ(n, d) = 2^n`. -/
theorem coverCount_eq_two_pow_of_le {n d : ℕ} (h : n ≤ d) : coverCount n d = 2 ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [coverCount_succ, pow_succ', ← Nat.sum_range_choose m]
    congr 1
    refine (Finset.sum_subset (Finset.range_mono h) fun k _ hk ↦ ?_).symm
    exact Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hk; omega)

/-- Every central arrangement count satisfies `Ξ(n, d) ≤ 2^n`. -/
theorem coverCount_le_two_pow (n d : ℕ) : coverCount n d ≤ 2 ^ n :=
  (coverCount_mono_right n (le_max_right n d)).trans_eq
    (coverCount_eq_two_pow_of_le (le_max_left n d))

/-- Characterization from Section 3.1: `Ξ(n, d) = 2^n` if and only if `n ≤ d`. -/
theorem coverCount_eq_two_pow_iff {n d : ℕ} : coverCount n d = 2 ^ n ↔ n ≤ d := by
  refine ⟨fun heq ↦ ?_, coverCount_eq_two_pow_of_le⟩
  by_contra hlt; push Not at hlt
  cases n with
  | zero => omega
  | succ m =>
    rw [coverCount_succ, pow_succ', ← Nat.sum_range_choose m] at heq
    have hsum_eq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) heq
    have hle : ∑ k ∈ Finset.range d, Nat.choose m k + Nat.choose m m ≤
        ∑ k ∈ Finset.range (m + 1), Nat.choose m k := by
      rw [Finset.sum_range_succ]
      exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _
    rw [Nat.choose_self] at hle; omega

private lemma choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k :=
  calc Nat.choose n k
    _ ≤ k.factorial * Nat.choose n k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

/-- Polynomial upper bound `Ξ(n, d) ≤ 2 n^d` for `d ≤ n` (explicit form of `O(n^d)` in Section 3.1
and Remark `rem:betterbound`). -/
theorem coverCount_le_two_mul_pow {n d : ℕ} (h : d ≤ n) : coverCount n d ≤ 2 * n ^ d := by
  cases d with
  | zero => cases n <;> simp
  | succ d' =>
    cases n with
    | zero => omega
    | succ m =>
      rw [coverCount_succ]
      refine Nat.mul_le_mul_left 2 ?_
      calc ∑ k ∈ Finset.range (d' + 1), Nat.choose m k
        _ ≤ ∑ _k ∈ Finset.range (d' + 1), (m + 1) ^ d' :=
            Finset.sum_le_sum fun k hk ↦ (choose_le_pow m k).trans <|
              (Nat.pow_le_pow_left (Nat.le_succ m) k).trans
                (Nat.pow_le_pow_right (Nat.succ_pos m) (by rw [Finset.mem_range] at hk; omega))
        _ = (d' + 1) * (m + 1) ^ d' := by simp
        _ ≤ (m + 1) * (m + 1) ^ d' := Nat.mul_le_mul_right _ h
        _ = (m + 1) ^ (d' + 1) := (pow_succ' (m + 1) d').symm

end CoverCount

section CoverTheorem

/-- Binary sign patterns of `x : Fin n → E` realized on a linear subspace `V ≤ E`. -/
def subspaceSignPatterns {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (V : Submodule ℝ E) (x : Fin n → E) : Set (Fin n → Bool) :=
  {π | ∃ w ∈ V, ∀ i, (π i = true → 0 < ⟪w, x i⟫) ∧ (π i = false → ⟪w, x i⟫ < 0)}

theorem subspaceSignPatterns_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (V : Submodule ℝ E) (x : Fin n → E) :
    subspaceSignPatterns V x =
      {π | ∃ w ∈ V, ∀ i, (π i = true → 0 < ⟪w, x i⟫) ∧ (π i = false → ⟪w, x i⟫ < 0)} := by
  rw [subspaceSignPatterns]

theorem subspaceSignPatterns_top_eq_nonemptyDualRegions {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    subspaceSignPatterns (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) x =
      nonemptyDualRegions x := by
  ext π
  simp only [subspaceSignPatterns_def, mem_nonemptyDualRegions_iff, dualRegion_def,
    Set.mem_ofPred_eq, Submodule.mem_top, true_and, Set.Nonempty, Set.mem_iInter, openHalfSpace_def]
  exact exists_congr fun w ↦ forall_congr' fun i ↦ by cases π i <;> simp

/-- **Cover's theorem for central hyperplane arrangements** (deletion-restriction proof): for any
finite-dimensional real inner product space `E`, subspace `V ≤ E`, and `n` normals `x : Fin n → E`,
at most `Ξ(n, dim V)` binary sign patterns are realized on `V`. -/
theorem ncard_subspaceSignPatterns_le_coverCount {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (V : Submodule ℝ E) (x : Fin n → E) :
    (subspaceSignPatterns V x).ncard ≤ coverCount n (Module.finrank ℝ V) := by
  induction n generalizing V with
  | zero =>
    rw [coverCount_zero_left]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
  | succ n ih =>
    let x' : Fin n → E := fun i ↦ x i.castSucc
    let v : E := x (Fin.last n)
    let H : Submodule ℝ E :=
      { carrier := {w | ⟪w, v⟫ = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change ⟪a + b, v⟫ = 0; rw [inner_add_left, ha, hb, add_zero]
        smul_mem' := fun c {a} ha ↦ by
          change ⟪c • a, v⟫ = 0; rw [inner_smul_left, ha, mul_zero] }
    by_cases hVH : V ≤ H
    · have hempty : subspaceSignPatterns V x = ∅ := by
        ext π
        simp only [subspaceSignPatterns_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨w, hwV, hw⟩
        have h0 : ⟪w, v⟫ = 0 := hVH hwV
        cases hπ : π (Fin.last n)
        · linarith [(hw (Fin.last n)).2 hπ]
        · linarith [(hw (Fin.last n)).1 hπ]
      rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
    · let W : Submodule ℝ E := V ⊓ H
      have hdim_lt : Module.finrank ℝ W < Module.finrank ℝ V :=
        Submodule.finrank_lt_finrank_of_lt <|
          lt_of_le_of_ne inf_le_left fun heq ↦ hVH (heq ▸ inf_le_right)
      let f : Bool → (Fin n → Bool) → (Fin (n + 1) → Bool) := fun b π' ↦ Fin.snoc π' b
      let T : Bool → Set (Fin n → Bool) := fun b ↦ {π' | f b π' ∈ subspaceSignPatterns V x}
      have hS_eq : subspaceSignPatterns V x = (f true '' T true) ∪ (f false '' T false) := by
        ext π; constructor
        · intro hπ
          have hsnoc : Fin.snoc (Fin.init π) (π (Fin.last n)) = π := Fin.snoc_init_self π
          cases hb : π (Fin.last n)
          · exact Or.inr ⟨Fin.init π,
              by simp only [T, f, Set.mem_ofPred_eq]; rwa [← hb, hsnoc],
              by dsimp only [f]; rwa [← hb]⟩
          · exact Or.inl ⟨Fin.init π,
              by simp only [T, f, Set.mem_ofPred_eq]; rwa [← hb, hsnoc],
              by dsimp only [f]; rwa [← hb]⟩
        · rintro (⟨_, hπ', rfl⟩ | ⟨_, hπ', rfl⟩) <;> exact hπ'
      have hdisj : Disjoint (f true '' T true) (f false '' T false) := by
        rw [Set.disjoint_left]
        rintro _ ⟨π₁, _, rfl⟩ ⟨π₂, _, hEq⟩
        have hlast := congrFun hEq (Fin.last n); simp [f] at hlast
      have hinj : ∀ b : Bool, Function.Injective (f b) := fun b π₁ π₂ hEq ↦
        funext fun i ↦ by simpa [f, Fin.snoc_castSucc] using congrFun hEq i.castSucc
      have hcard_S : (subspaceSignPatterns V x).ncard = (T true).ncard + (T false).ncard := by
        rw [hS_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective _ (hinj true), Set.ncard_image_of_injective _ (hinj false)]
      have hunion_sub : T true ∪ T false ⊆ subspaceSignPatterns V x' := by
        rintro π' (⟨w, hwV, hw⟩ | ⟨w, hwV, hw⟩) <;>
          exact ⟨w, hwV, fun i ↦ by simpa [x', f, Fin.snoc_castSucc] using hw i.castSucc⟩
      have hinter_sub : T true ∩ T false ⊆ subspaceSignPatterns W x' := by
        rintro π' ⟨⟨w₁, hw₁V, hw₁⟩, ⟨w₂, hw₂V, hw₂⟩⟩
        have h1 : 0 < ⟪w₁, v⟫ := (hw₁ (Fin.last n)).1 (by simp [f])
        have h2 : ⟪w₂, v⟫ < 0 := (hw₂ (Fin.last n)).2 (by simp [f])
        set a : ℝ := -⟪w₂, v⟫; set b : ℝ := ⟪w₁, v⟫
        have ha : 0 < a := by linarith
        refine ⟨a • w₁ + b • w₂, ⟨V.add_mem (V.smul_mem a hw₁V) (V.smul_mem b hw₂V), ?_⟩, ?_⟩
        · change ⟪a • w₁ + b • w₂, v⟫ = 0
          rw [inner_add_left, inner_smul_left, inner_smul_left]; simp [a, b]; ring
        · intro i
          have h1i := hw₁ i.castSucc; have h2i := hw₂ i.castSucc
          simp only [f, Fin.snoc_castSucc] at h1i h2i
          refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
          · dsimp only [x']
            rw [inner_add_left, inner_smul_left, inner_smul_left]
            simp only [RCLike.conj_to_real]; nlinarith [h1i.1 ht, h2i.1 ht]
          · dsimp only [x']
            rw [inner_add_left, inner_smul_left, inner_smul_left]
            simp only [RCLike.conj_to_real]; nlinarith [h1i.2 hf, h2i.2 hf]
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Module.finrank ℝ V ≠ 0)
      calc (subspaceSignPatterns V x).ncard
        _ = (T true ∪ T false).ncard + (T true ∩ T false).ncard := by
            rw [hcard_S, Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _)]
        _ ≤ (subspaceSignPatterns V x').ncard + (subspaceSignPatterns W x').ncard :=
            Nat.add_le_add (Set.ncard_le_ncard hunion_sub) (Set.ncard_le_ncard hinter_sub)
        _ ≤ coverCount n (Module.finrank ℝ V) + coverCount n (Module.finrank ℝ W) :=
            Nat.add_le_add (ih V x') (ih W x')
        _ ≤ coverCount n (d' + 1) + coverCount n d' := by
            rw [hd']; exact Nat.add_le_add_left (coverCount_mono_right n (by omega)) _
        _ = coverCount (n + 1) (Module.finrank ℝ V) := by rw [hd', coverCount_succ_succ]

/-- **Cover's upper bound for dual regions** (Section 3.1): the number of nonempty open dual
regions `|Θ|` induced by `n` input points in `ℝᵈ` is at most `Ξ(n, d)`. -/
theorem card_nonemptyDualRegions_le_coverCount {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (nonemptyDualRegions x).ncard ≤ coverCount n d := by
  rw [← subspaceSignPatterns_top_eq_nonemptyDualRegions]
  simpa [finrank_top, finrank_euclideanSpace_fin] using
    ncard_subspaceSignPatterns_le_coverCount (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) x

end CoverTheorem

section ExtremePointBounds

variable {d n : ℕ}

private lemma add_mem_closure_dualRegion {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {π : Fin n → Bool} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ closure (dualRegion x π)) (hv : v ∈ closure (dualRegion x π)) :
    u + v ∈ closure (dualRegion x π) := by
  have himg := image_closure_subset_closure_image (f := fun q : EuclideanSpace ℝ (Fin d) × _ ↦
    q.1 + q.2) continuous_add ⟨(u, v), by rw [closure_prod_eq]; exact ⟨hu, hv⟩, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  rw [dualRegion_def, Set.mem_iInter] at ha hb ⊢
  intro i; have hai := ha i; have hbi := hb i
  rw [openHalfSpace_def] at hai hbi ⊢
  cases hπ : π i <;>
    · simp only [hπ, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hai hbi ⊢
      rw [inner_add_left]; linarith

private lemma smul_mem_closure_dualRegion {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {π : Fin n → Bool} {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ closure (dualRegion x π))
    {c : ℝ} (hc : 0 < c) :
    c • u ∈ closure (dualRegion x π) := by
  have himg := image_closure_subset_closure_image (f := fun w : EuclideanSpace ℝ (Fin d) ↦ c • w)
    (continuous_const_smul c) ⟨u, hu, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨a, ha, rfl⟩
  rw [← dualStratum_univ] at ha ⊢
  exact smul_mem_dualStratum ha hc

private lemma eq_of_mem_extremeSet_of_mem_closure_dualRegion {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x))
    {π : Fin n → Bool} {w₁ w₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hw₁ : w₁ ∈ extremeSet x p) (hc₁ : w₁.1 ∈ closure (dualRegion x π))
    (hc₂ : w₂.1 ∈ closure (dualRegion x π))
    (heq : reluNetPreAdjoint x p w₁ = reluNetPreAdjoint x p w₂) :
    w₁ = w₂ := by
  by_contra hne
  set z := gatedVector x p Finset.univ π
  have hη₁ : reluNetPreAdjoint x p w₁ = ⟪z, w₁.1⟫ :=
    reluNetPreAdjoint_eq_inner_gatedVector p (by rwa [dualStratum_univ])
  have hη₂ : reluNetPreAdjoint x p w₂ = ⟪z, w₂.1⟫ :=
    reluNetPreAdjoint_eq_inner_gatedVector p (by rwa [dualStratum_univ])
  have hsum_ne : w₁.1 + w₂.1 ≠ 0 := fun h0 ↦ by
    have h1 : reluNetPreAdjoint x p w₂ = -reluNetPreAdjoint x p w₁ := by
      rw [hη₂, eq_neg_of_add_eq_zero_right h0, inner_neg_right, hη₁]
    have hzero : reluNetPreAdjoint x p w₁ = 0 := by linarith
    rw [mem_extremeSet_iff, hzero, abs_zero] at hw₁; norm_num at hw₁
  have hdiff_pos : 0 < ‖w₁.1 - w₂.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h))
  have hr_pos : 0 < ‖w₁.1 + w₂.1‖ := norm_pos_iff.mpr hsum_ne
  have hpara : ‖w₁.1 + w₂.1‖ ^ 2 + ‖w₁.1 - w₂.1‖ ^ 2 = 4 := by
    have hw1 : ‖w₁.1‖ = 1 := by simp
    have hw2 : ‖w₂.1‖ = 1 := by simp
    have h1 := norm_add_sq_real w₁.1 w₂.1; have h2 := norm_sub_sq_real w₁.1 w₂.1
    rw [hw1, hw2] at h1 h2; linarith
  have hr_lt : ‖w₁.1 + w₂.1‖ < 2 := by nlinarith [sq_pos_of_pos hdiff_pos]
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖w₁.1 + w₂.1‖⁻¹ • (w₁.1 + w₂.1), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']⟩
  have hu_clos : u.1 ∈ closure (dualRegion x π) :=
    smul_mem_closure_dualRegion (add_mem_closure_dualRegion hc₁ hc₂) (inv_pos.mpr hr_pos)
  have hηu : reluNetPreAdjoint x p u = ‖w₁.1 + w₂.1‖⁻¹ * (2 * reluNetPreAdjoint x p w₁) := by
    rw [reluNetPreAdjoint_eq_inner_gatedVector p (by rwa [dualStratum_univ])]
    change ⟪z, ‖w₁.1 + w₂.1‖⁻¹ • (w₁.1 + w₂.1)⟫ = _
    rw [inner_smul_right, inner_add_right, ← hη₁, ← hη₂, ← heq]; ring
  have habs_gt : 1 < |reluNetPreAdjoint x p u| := by
    rw [hηu, abs_mul, abs_of_pos (inv_pos.mpr hr_pos), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), mem_extremeSet_iff.mp hw₁, mul_one, inv_mul_eq_div,
      one_lt_div hr_pos]
    exact hr_lt
  have habs_le : |reluNetPreAdjoint x p u| ≤ 1 := by
    have h := ContinuousMap.norm_coe_le_norm (reluNetPreAdjoint x p) u
    rw [Real.norm_eq_abs] at h; exact h.trans (mem_dualFeasibleSet_iff.mp hp)
  linarith

private lemma ncard_extremeSet_inter_closure_dualRegion_le_two
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x)) (π : Fin n → Bool) :
    ({w ∈ extremeSet x p | w.1 ∈ closure (dualRegion x π)}).ncard ≤ 2 := by
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Bool :=
    fun w ↦ decide (0 < reluNetPreAdjoint x p w)
  have hinj : Set.InjOn f {w ∈ extremeSet x p | w.1 ∈ closure (dualRegion x π)} := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    have hval : reluNetPreAdjoint x p w₁ = reluNetPreAdjoint x p w₂ := by
      rcases eq_or_eq_neg_of_abs_eq (mem_extremeSet_iff.mp hw₁.1) with h1 | h1 <;>
        rcases eq_or_eq_neg_of_abs_eq (mem_extremeSet_iff.mp hw₂.1) with h2 | h2
      · rw [h1, h2]
      · exfalso; simp only [f, h1, h2] at hfeq; norm_num at hfeq
      · exfalso; simp only [f, h1, h2] at hfeq; norm_num at hfeq
      · rw [h1, h2]
    exact eq_of_mem_extremeSet_of_mem_closure_dualRegion hp hw₁.1 hw₁.2 hw₂.2 hval
  exact (Set.ncard_le_ncard_of_injOn f (fun _ _ ↦ Set.mem_univ _) hinj
    (Set.toFinite _)).trans_eq (by simp)

private lemma exists_forall_inner_ne_zero {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, x i ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin d), ∀ i, ⟪v, x i⟫ ≠ 0 := by
  suffices ∀ s : Finset (Fin n), ∃ v : EuclideanSpace ℝ (Fin d), ∀ i ∈ s, ⟪v, x i⟫ ≠ 0 by
    obtain ⟨v, hv⟩ := this Finset.univ; exact ⟨v, fun i ↦ hv i (Finset.mem_univ i)⟩
  intro s; classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases huj : ⟪u, x j⟫ = 0
    · have hopen : IsOpen (⋂ i ∈ s, {t : ℝ | ⟪u + t • x j, x i⟫ ≠ 0}) :=
        s.finite_toSet.isOpen_biInter fun i _ ↦ isOpen_ne_fun
          ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const)
          continuous_const
      have h0 : (0 : ℝ) ∈ ⋂ i ∈ s, {t : ℝ | ⟪u + t • x j, x i⟫ ≠ 0} := by simpa using hu
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0)
      refine ⟨u + (δ / 2) • x j, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [inner_add_left, huj, zero_add, inner_smul_left, RCLike.conj_to_real]
        exact mul_ne_zero (by linarith) (inner_self_ne_zero.mpr (hx i))
      · exact Set.mem_iInter₂.mp (hδ (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith))
          i his
    · exact ⟨u, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ huj) (hu i)⟩

private lemma ray_mem_nonemptyDualRegions_and_closure {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ⟪v, x i⟫ ≠ 0) :
    let π : Fin n → Bool :=
      fun i ↦ if ⟪w₀, x i⟫ = 0 then decide (0 < ⟪v, x i⟫) else decide (0 < ⟪w₀, x i⟫)
    π ∈ nonemptyDualRegions x ∧ w₀ ∈ closure (dualRegion x π) := by
  classical
  intro π
  let S_nz : Finset (Fin n) := Finset.univ.filter fun i ↦ ⟪w₀, x i⟫ ≠ 0
  have hopen : IsOpen (⋂ i ∈ S_nz, {t : ℝ | 0 < ⟪w₀, x i⟫ * ⟪w₀ + t • v, x i⟫}) :=
    S_nz.finite_toSet.isOpen_biInter fun i _ ↦ isOpen_lt continuous_const <|
      continuous_const.mul
        ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const)
  have h0 : (0 : ℝ) ∈ ⋂ i ∈ S_nz, {t : ℝ | 0 < ⟪w₀, x i⟫ * ⟪w₀ + t • v, x i⟫} := by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, zero_smul, add_zero, S_nz, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact fun i hi ↦ mul_self_pos.mpr hi
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0)
  have hray : ∀ t : ℝ, 0 < t → t < δ → w₀ + t • v ∈ dualRegion x π := by
    intro t ht_pos ht_lt
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
    rw [dualRegion_def, Set.mem_iInter]; intro i; rw [openHalfSpace_def]
    by_cases hw0 : ⟪w₀, x i⟫ = 0
    · have hinner : ⟪w₀ + t • v, x i⟫ = t * ⟪v, x i⟫ := by
        rw [inner_add_left, hw0, zero_add, inner_smul_left, RCLike.conj_to_real]
      by_cases hvpos : 0 < ⟪v, x i⟫
      · simp only [π, hw0, ↓reduceIte, hvpos, decide_true, Set.mem_ofPred_eq]
        rw [hinner]; exact mul_pos ht_pos hvpos
      · simp only [π, hw0, ↓reduceIte, hvpos, decide_false, Bool.false_eq_true, Set.mem_ofPred_eq]
        rw [hinner]; exact mul_neg_of_pos_of_neg ht_pos (lt_of_le_of_ne (not_lt.mp hvpos) (hv i))
    · have hmul : 0 < ⟪w₀, x i⟫ * ⟪w₀ + t • v, x i⟫ :=
        Set.mem_iInter₂.mp (hδ ht_ball) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩)
      by_cases hwpos : 0 < ⟪w₀, x i⟫
      · simp only [π, hw0, ↓reduceIte, hwpos, decide_true, Set.mem_ofPred_eq]; nlinarith
      · have hwneg : ⟪w₀, x i⟫ < 0 := lt_of_le_of_ne (not_lt.mp hwpos) hw0
        simp only [π, hw0, ↓reduceIte, hwpos, decide_false, Bool.false_eq_true, Set.mem_ofPred_eq]
        nlinarith
  refine ⟨mem_nonemptyDualRegions_iff.mpr
      ⟨w₀ + (δ / 2) • v, hray (δ / 2) (half_pos hδ_pos) (by linarith)⟩, ?_⟩
  have htend : Tendsto (fun k : ℕ ↦ w₀ + (δ / ((k : ℝ) + 2)) • v) atTop (𝓝 w₀) := by
    have hzero : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (hzero.smul_const v)
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  exact hray _ (div_pos hδ_pos hk_pos) ((div_lt_iff₀ hk_pos).mpr (by nlinarith))

/-- **Sharp extreme-point bound**: when every data vector `x^i` is nonzero and `p` is dual
feasible (`‖K_* p‖_∞ ≤ 1`), the number of extreme points `{w ∈ 𝕊^{d-1} | |K_* p(w)| = 1}` is at
most the number `|Θ|` of nonempty open dual regions. -/
theorem card_extremeSet_le_card_nonemptyDualRegions {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, x i ≠ 0) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x)) :
    (extremeSet x p).ncard ≤ (nonemptyDualRegions x).ncard := by
  classical
  set S := extremeSet x p
  set S_int := {w ∈ S | activeSet x w.1 = Finset.univ}
  set S_bdy := S \ S_int
  set Θ := nonemptyDualRegions x
  set Θ_int := (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ signPattern x w.1) '' S_int
  set Θ_rem := Θ \ Θ_int
  have hS_fin : S.Finite := finite_extremeSet_of_mem_dualFeasibleSet hp
  have hS_int_sub : S_int ⊆ S := Set.sep_subset _ _
  have hS_int_fin : S_int.Finite := hS_fin.subset hS_int_sub
  have hS_bdy_fin : S_bdy.Finite := hS_fin.subset Set.sdiff_subset
  have hΘ_int_sub : Θ_int ⊆ Θ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_nonemptyDualRegions_iff, ← dualStratum_univ, ← hw.2]
    exact ⟨w.1, mem_dualStratum_activeSet x w.1⟩
  have h_uniq_int : ∀ w ∈ S_int, ∀ w' ∈ S,
      w'.1 ∈ closure (dualRegion x (signPattern x w.1)) → w' = w := by
    intro w hw w' hw' hclos; by_contra hne
    have hw_reg : w.1 ∈ dualStratum x Finset.univ (signPattern x w.1) := by
      rw [← hw.2]; exact mem_dualStratum_activeSet x w.1
    have hlt := (unique_extreme_in_dualStratum hp hw_reg (mem_extremeSet_iff.mp hw.1)).2.2.2 w'
      (by rwa [dualStratum_univ]) hne
    rw [mem_extremeSet_iff.mp hw'] at hlt; exact lt_irrefl 1 hlt
  have hinj_int : Set.InjOn (fun w : Metric.sphere _ 1 ↦ signPattern x w.1) S_int := by
    intro w₁ hw₁ w₂ hw₂ hEq; dsimp only at hEq
    have hw₂_reg : w₂.1 ∈ dualRegion x (signPattern x w₁.1) := by
      rw [hEq, ← dualStratum_univ, ← hw₂.2]; exact mem_dualStratum_activeSet x w₂.1
    exact (h_uniq_int w₁ hw₁ w₂ hw₂.1 (subset_closure hw₂_reg)).symm
  have hnot_bdy_int : ∀ w ∈ S_bdy, ∀ π ∈ Θ_int, w.1 ∉ closure (dualRegion x π) := by
    rintro w hw _ ⟨w₀, hw₀, rfl⟩ hclos; exact hw.2 ((h_uniq_int w₀ hw₀ w hw.1 hclos) ▸ hw₀)
  obtain ⟨v, hv⟩ := exists_forall_inner_ne_zero hx
  have hneg_v : ∀ i, ⟪-v, x i⟫ ≠ 0 := fun i ↦ by rw [inner_neg_left]; exact neg_ne_zero.mpr (hv i)
  let F_bdy := hS_bdy_fin.toFinset
  let F_rem := (Set.toFinite Θ_rem).toFinset
  have hleft : 2 * F_bdy.card ≤
      ∑ w ∈ F_bdy, (F_rem.filter fun π ↦ w.1 ∈ closure (dualRegion x π)).card := by
    calc 2 * F_bdy.card
      _ = ∑ _w ∈ F_bdy, 2 := by simp [mul_comm]
      _ ≤ ∑ w ∈ F_bdy, (F_rem.filter fun π ↦ w.1 ∈ closure (dualRegion x π)).card := by
          refine Finset.sum_le_sum fun w hwF ↦ ?_
          have hw : w ∈ S_bdy := hS_bdy_fin.mem_toFinset.mp hwF
          obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, ⟪w.1, x j₀⟫ = 0 := by
            by_contra hall; push Not at hall
            exact hw.2 ⟨hw.1, by ext i; simp [activeSet_def, hall i]⟩
          let π₁ : Fin n → Bool :=
            fun i ↦ if ⟪w.1, x i⟫ = 0 then decide (0 < ⟪v, x i⟫) else decide (0 < ⟪w.1, x i⟫)
          let π₂ : Fin n → Bool :=
            fun i ↦ if ⟪w.1, x i⟫ = 0 then decide (0 < ⟪-v, x i⟫) else decide (0 < ⟪w.1, x i⟫)
          obtain ⟨hπ₁_Θ, hπ₁_cl⟩ := ray_mem_nonemptyDualRegions_and_closure (w₀ := w.1) hv
          obtain ⟨hπ₂_Θ, hπ₂_cl⟩ := ray_mem_nonemptyDualRegions_and_closure (w₀ := w.1) hneg_v
          have hne_π : π₁ ≠ π₂ := fun hEq ↦ by
            have hj := congrFun hEq j₀
            simp only [π₁, π₂, hj₀, ↓reduceIte, inner_neg_left] at hj
            by_cases hpos : 0 < ⟪v, x j₀⟫
            · have hneg : ¬ (0 < -⟪v, x j₀⟫) := by linarith
              simp [hpos, hneg] at hj
            · have hneg : 0 < -⟪v, x j₀⟫ := by linarith [lt_of_le_of_ne (not_lt.mp hpos) (hv j₀)]
              simp [hpos, hneg] at hj
          have hsub : ({π₁, π₂} : Finset (Fin n → Bool)) ⊆
              F_rem.filter fun π ↦ w.1 ∈ closure (dualRegion x π) := by
            intro π hπ
            rw [Finset.mem_filter, Set.Finite.mem_toFinset]
            rcases Finset.mem_insert.mp hπ with rfl | hπ'
            · exact ⟨⟨hπ₁_Θ, fun h ↦ hnot_bdy_int w hw π₁ h hπ₁_cl⟩, hπ₁_cl⟩
            · rw [Finset.mem_singleton.mp hπ']
              exact ⟨⟨hπ₂_Θ, fun h ↦ hnot_bdy_int w hw π₂ h hπ₂_cl⟩, hπ₂_cl⟩
          exact (Finset.card_pair hne_π).symm.trans_le (Finset.card_le_card hsub)
  have hright : ∑ π ∈ F_rem, (F_bdy.filter fun w ↦ w.1 ∈ closure (dualRegion x π)).card ≤
      2 * F_rem.card := by
    calc ∑ π ∈ F_rem, (F_bdy.filter fun w ↦ w.1 ∈ closure (dualRegion x π)).card
      _ ≤ ∑ _π ∈ F_rem, 2 := Finset.sum_le_sum fun π _ ↦ by
          have hcard_eq : (F_bdy.filter fun w ↦ w.1 ∈ closure (dualRegion x π)).card =
              ({w ∈ S_bdy | w.1 ∈ closure (dualRegion x π)}).ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [F_bdy]
          rw [hcard_eq]
          have hsub_ext : {w ∈ S_bdy | w.1 ∈ closure (dualRegion x π)} ⊆
              {w ∈ S | w.1 ∈ closure (dualRegion x π)} := fun _ hw ↦ ⟨hw.1.1, hw.2⟩
          exact (Set.ncard_le_ncard hsub_ext (hS_fin.subset (Set.sep_subset _ _))).trans
            (ncard_extremeSet_inter_closure_dualRegion_le_two hp π)
      _ = 2 * F_rem.card := by simp [mul_comm]
  have hdouble :
      ∑ w ∈ F_bdy, (F_rem.filter fun π ↦ w.1 ∈ closure (dualRegion x π)).card =
      ∑ π ∈ F_rem, (F_bdy.filter fun w ↦ w.1 ∈ closure (dualRegion x π)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hFbdy : F_bdy.card = S_bdy.ncard := by
    rw [← Set.ncard_coe_finset, hS_bdy_fin.coe_toFinset]
  have hFrem : F_rem.card = Θ_rem.ncard := by
    rw [← Set.ncard_coe_finset, (Set.toFinite Θ_rem).coe_toFinset]
  have hS_split : S.ncard = S_int.ncard + S_bdy.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_right hS_int_fin hS_bdy_fin,
      Set.union_sdiff_cancel hS_int_sub]
  have hΘ_split : Θ.ncard = Θ_int.ncard + Θ_rem.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
      Set.union_sdiff_cancel hΘ_int_sub]
  have hint_le : S_int.ncard ≤ Θ_int.ncard :=
    Set.ncard_le_ncard_of_injOn (fun w : Metric.sphere _ 1 ↦ signPattern x w.1)
      (Set.mapsTo_image _ _) hinj_int (Set.toFinite _)
  omega

/-- **Unconditional sharp Cover bound on extreme points**: for arbitrary data points
`x : Fin n → ℝᵈ` (without requiring `x^i ≠ 0`) and any dual-feasible `p`, the extreme set has
cardinality at most `Ξ(n, d)`. -/
theorem card_extremeSet_le_coverCount {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x)) :
    (extremeSet x p).ncard ≤ coverCount n d := by
  cases d with
  | zero =>
    have hempty : extremeSet x p = ∅ := by
      ext w; exfalso; have hw : ‖w.1‖ = 1 := by simp
      rw [Subsingleton.elim w.1 0, norm_zero] at hw; norm_num at hw
    rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
  | succ d' =>
    classical
    let I_nz : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
    let e : Fin I_nz.card ≃ I_nz := I_nz.equivFin.symm
    let x' : Fin I_nz.card → EuclideanSpace ℝ (Fin (d' + 1)) := fun j ↦ x (e j).1
    let p' : EuclideanSpace ℝ (Fin I_nz.card) := WithLp.toLp 2 fun j ↦ p.ofLp (e j).1
    have hpre : reluNetPreAdjoint x' p' = reluNetPreAdjoint x p := by
      ext w
      simp only [reluNetPreAdjoint_apply, x', p']
      have hsum_sub : ∑ i : Fin n, p.ofLp i * Real.relu ⟪w.1, x i⟫ =
          ∑ i ∈ I_nz, p.ofLp i * Real.relu ⟪w.1, x i⟫ := by
        refine (Finset.sum_subset (Finset.subset_univ I_nz) fun i _ hi ↦ ?_).symm
        simp only [I_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rw [hi, inner_zero_right, Real.relu_zero, mul_zero]
      rw [hsum_sub, ← Finset.sum_attach I_nz]
      exact Fintype.sum_equiv e (fun j ↦ p.ofLp (e j).1 * Real.relu ⟪w.1, x (e j).1⟫)
        (fun i : I_nz ↦ p.ofLp i.1 * Real.relu ⟪w.1, x i.1⟫) (fun _ ↦ rfl)
    have hp' : p' ∈ dualFeasibleSet (reluNetPreAdjoint x') := by
      rw [mem_dualFeasibleSet_iff, hpre]; exact mem_dualFeasibleSet_iff.mp hp
    have hx' : ∀ j, x' j ≠ 0 := fun j ↦ (Finset.mem_filter.mp (e j).2).2
    have hext_eq : extremeSet x p = extremeSet x' p' := by ext w; simp [mem_extremeSet_iff, hpre]
    have hm_le : I_nz.card ≤ n := (Finset.card_le_card (Finset.subset_univ I_nz)).trans_eq (by simp)
    calc (extremeSet x p).ncard
      _ = (extremeSet x' p').ncard := by rw [hext_eq]
      _ ≤ (nonemptyDualRegions x').ncard := card_extremeSet_le_card_nonemptyDualRegions hx' hp'
      _ ≤ coverCount I_nz.card (d' + 1) := card_nonemptyDualRegions_le_coverCount x'
      _ ≤ coverCount n (d' + 1) := coverCount_mono_left hm_le (Nat.succ_pos d')

end ExtremePointBounds

section CrudeBoundAndRemarks

variable {d n : ℕ}

/-- Upper bound `max_{0 ≤ k ≤ n} C(n, k) Ξ(n - k, d - k)` from Lemma `lem:crudebound`, using the
convention `Ξ(n - k, d - k) = 0` when `d < k`. -/
def crudeBound (n d : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun k ↦
    if k ≤ d then Nat.choose n k * coverCount (n - k) (d - k) else 0

theorem crudeBound_def (n d : ℕ) :
    crudeBound n d = (Finset.range (n + 1)).sup fun k ↦
      if k ≤ d then Nat.choose n k * coverCount (n - k) (d - k) else 0 := by
  rw [crudeBound]

/-- Cover's bound `Ξ(n, d)` is the `k = 0` term of `crudeBound n d`. -/
theorem coverCount_le_crudeBound (n d : ℕ) : coverCount n d ≤ crudeBound n d := by
  rw [crudeBound_def]
  simpa using Finset.le_sup (f := fun k ↦
    if k ≤ d then Nat.choose n k * coverCount (n - k) (d - k) else 0)
    (Finset.mem_range.mpr (Nat.succ_pos n))

/-- **Remark `rem:betterbound` (intermediate comparison)**:
`max_{0 ≤ k ≤ n} C(n, k) Ξ(n - k, d - k) ≤ max_{0 ≤ k ≤ n} C(n, k) 2^{n - k}`. -/
theorem crudeBound_le_sup_choose_mul_two_pow (n d : ℕ) :
    crudeBound n d ≤ (Finset.range (n + 1)).sup fun k ↦ Nat.choose n k * 2 ^ (n - k) := by
  rw [crudeBound_def]
  refine Finset.sup_le fun k hk ↦ le_trans ?_
    (Finset.le_sup (f := fun j ↦ Nat.choose n j * 2 ^ (n - j)) hk)
  split_ifs
  · exact Nat.mul_le_mul_left _ (coverCount_le_two_pow (n - k) (d - k))
  · exact Nat.zero_le _

/-- **Remark `rem:betterbound` (comparison with `eq:roughbound`)**:
`max_{0 ≤ k ≤ n} C(n, k) Ξ(n - k, d - k) ≤ 3^n`. -/
theorem crudeBound_le_three_pow (n d : ℕ) : crudeBound n d ≤ 3 ^ n := by
  refine (crudeBound_le_sup_choose_mul_two_pow n d).trans (Finset.sup_le fun k hk ↦ ?_)
  calc Nat.choose n k * 2 ^ (n - k)
    _ ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j * 2 ^ (n - j) :=
        Finset.single_le_sum (f := fun j ↦ Nat.choose n j * 2 ^ (n - j))
          (fun _ _ ↦ Nat.zero_le _) hk
    _ = ∑ j ∈ Finset.range (n + 1), 1 ^ j * 2 ^ (n - j) * Nat.choose n j :=
        Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (1 + 2) ^ n := (add_pow 1 2 n).symm
    _ = 3 ^ n := by norm_num

/-- **Remark `rem:betterbound` (polynomial regime `d ≤ n`)**: explicit `O(n^d)` upper bound
`max_{0 ≤ k ≤ n} C(n, k) Ξ(n - k, d - k) ≤ 2 n^d` whenever `d ≤ n` (in particular for `n > d`). -/
theorem crudeBound_le_two_mul_pow {n d : ℕ} (h : d ≤ n) : crudeBound n d ≤ 2 * n ^ d := by
  rw [crudeBound_def]
  refine Finset.sup_le fun k _ ↦ ?_
  split_ifs with hkd
  · calc Nat.choose n k * coverCount (n - k) (d - k)
      _ ≤ n ^ k * (2 * (n - k) ^ (d - k)) :=
          Nat.mul_le_mul (choose_le_pow n k) (coverCount_le_two_mul_pow (by omega))
      _ ≤ n ^ k * (2 * n ^ (d - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.sub_le n k) _))
      _ = 2 * (n ^ k * n ^ (d - k)) := by ring
      _ = 2 * n ^ (k + (d - k)) := by rw [← pow_add]
      _ = 2 * n ^ d := by rw [Nat.add_sub_cancel' hkd]
  · exact Nat.zero_le _

/-- **Lemma `lem:crudebound` (general dual-feasible form)**: for any input points `x : Fin n → ℝᵈ`
and any dual-feasible vector `p`, `|K_* p|` achieves `1` in at most
`max_{0 ≤ k ≤ n} C(n, k) Ξ(n - k, d - k)` points on `𝕊^{d-1}`. -/
theorem card_extremeSet_le_crudeBound {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x)) :
    (extremeSet x p).ncard ≤ crudeBound n d :=
  (card_extremeSet_le_coverCount hp).trans (coverCount_le_crudeBound n d)

/-- **Lemma `lem:crudebound` (hard-constrained dual certificate `η_0`)**. -/
theorem card_extremeSet_le_crudeBound_hard {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsDualHardMaximizer (reluNetPreAdjoint x) y₀ p₀) :
    (extremeSet x p₀).ncard ≤ crudeBound n d :=
  card_extremeSet_le_crudeBound ((isDualHardMaximizer_def _ _ _).mp hp₀).1

/-- **Lemma `lem:crudebound` (soft-constrained dual certificate `η_{λ,ζ}`)**: for every dual
maximizer `p` of `D_λ(y)`, `|K_* p|` achieves `1` in at most `crudeBound n d` points. -/
theorem card_extremeSet_le_crudeBound_soft {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} {y p : EuclideanSpace ℝ (Fin n)}
    (hp : IsDualSoftMaximizer (reluNetPreAdjoint x) lam y p) :
    (extremeSet x p).ncard ≤ crudeBound n d :=
  card_extremeSet_le_crudeBound ((isDualSoftMaximizer_def _ _ _ _).mp hp).1

/-- **Equation `eq:roughbound`**: for any input points `x : Fin n → ℝᵈ` and any dual-feasible `p`,
the extreme set `{w ∈ 𝕊^{d-1} | |K_* p(w)| = 1}` has cardinality at most `3^n`. -/
theorem card_extremeSet_le_three_pow {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x)) :
    (extremeSet x p).ncard ≤ 3 ^ n :=
  (card_extremeSet_le_crudeBound hp).trans (crudeBound_le_three_pow n d)

/-- Any Radon signed measure `μ` admitting a dual-feasible subgradient `K_* p ∈ ∂‖μ‖_TV` has finite
support of cardinality at most `Ξ(n, d)` (hence at most `crudeBound n d` and `3^n`). -/
theorem card_radonSupport_le_coverCount_of_mem_tvSubdiff {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x))
    {μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hsub : reluNetPreAdjoint x p ∈ tvSubdiff μ) :
    (radonSupport μ).ncard ≤ coverCount n d := by
  have hsub_ext : radonSupport μ ⊆ extremeSet x p := by
    rw [extremeSet_def]; exact radonSupport_subset_of_mem_tvSubdiff hsub
  exact (Set.ncard_le_ncard hsub_ext (finite_extremeSet_of_mem_dualFeasibleSet hp)).trans
    (card_extremeSet_le_coverCount hp)

end CrudeBoundAndRemarks

end Papers.arxiv_2603_17785
