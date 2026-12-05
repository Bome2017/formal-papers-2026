module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "On uniqueness sets and
   coefficients of multiple Walsh series converging over cubes", arXiv:2603.00747,
   https://arxiv.org/abs/2603.00747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00747.QuasimeasureContinuity
public import Papers.arxiv_2603_00747.QuasimeasureBlockLim

import Mathlib.Data.Nat.Log

/-!
# Uniqueness Sets of Dirichlet Type and Diagonal Planes (Theorems 3, 4, and 5)

Formalization of Section 3.3, Theorems 3 (`th-3-1`), 4 (`th-3-5`), and 5 (`th-3-2`), together with
the bounded-exponent counterexample for Theorem 3 and localized contradiction versions for use in
disjoint-union uniqueness results (`th-3-7`), for Anna Kazakova's `arXiv:2603.00747`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00747.partialDirichletTwoPowSet`,
  `partialDirichletTwoPowSet_isClosed`, `partialDirichletTwoPowSet_slice_pos`:
  the partial Dirichlet set `WD^{d-m}(2^K 1) × G^m`, closedness, and slice positivity.
* `Papers.arxiv_2603_00747.th_3_1_local`, `th_3_1`, `th_3_1_bounded_counterexample`,
  `th_3_1_const_one_counterexample`: localized contradiction and Theorem 3 (`th-3-1`) for
  unbounded `K`, plus counterexamples showing `WD^{d-m}(2^K 1) × G^m` fails to be a uniqueness
  set for constant sequences `K = fun _ ↦ k₀` (including `k₀ = 1` with `k_i ∈ ℕ`).
* `Papers.arxiv_2603_00747.dirichletSet_sdiff_pos`, `th_3_5_local`, `th_3_5`:
  cube-complement Haar positivity and Theorem 4 (`th-3-5`) for `WD^d(N 1)` under property P and
  bounded Hamming weight.
* `Papers.arxiv_2603_00747.th_3_2_local`, `th_3_2`:
  localized contradiction and Theorem 5 (`th-3-2`) for diagonal dyadic planes `D_m`.

## Source correspondence

* `Kazakova.tex`, Section 3.3 (`p-2-3`), equations `(RD_m(K))`,
  `(eq-3-1)`–`(W_)`, and Theorems `th-3-1`, `th-3-5`, `th-3-2`.

## Formalization Notes

* Theorem 3 (`th-3-1`, eq. `(3.25)`) omits the unboundedness hypothesis on `K = (k_i)`. For any
  constant `K = fun _ ↦ k₀` (in particular `k₀ = 1` with `k_i ∈ ℕ = {1, 2, ...}` as in
  `Kazakova.tex:131,951`), `WD^{d-m}(2^K 1) × G^m` is an `M`-set
  (`th_3_1_bounded_counterexample`, `th_3_1_const_one_counterexample`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

/-! ### Restriction of a quasimeasure to a dyadic cube and localized Lemma 5 -/

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private theorem mem_dyadicEnumCoset_of_ne {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {j₁ : Fin (2 ^ k₁)} {j₂ : Fin (2 ^ k₂)} (hj : j₁.val = j₂.val) (x : CantorDyadicGroup) :
    x ∈ CantorDyadicGroup.dyadicEnumCoset k₁ j₁ ↔
      x ∈ CantorDyadicGroup.dyadicEnumCoset k₂ j₂ := by
  subst hk; rw [Fin.ext hj]

private theorem mem_dyadicEnumCoset_subdiv {k n' : ℕ} (hn : n' = k + 1) (m : Fin (2 ^ k))
    (b : Fin 2) (j : Fin (2 ^ n')) (hj : j.val = 2 * m.val + b.val) (x : CantorDyadicGroup) :
    x ∈ CantorDyadicGroup.dyadicEnumCoset n' j ↔
      x ∈ CantorDyadicGroup.dyadicEnumCoset k m ∧ x k = if b = 0 then 0 else 1 := by
  subst hn; have hb := b.isLt
  simp only [CantorDyadicGroup.mem_dyadicEnumCoset_iff, hj]
  constructor
  · intro h; refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h1 := h i (by omega)
      rwa [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, Nat.testBit_succ,
        show (2 * m.val + b.val) / 2 = m.val by omega] at h1
    · have hk := h k (Nat.lt_succ_self k)
      rw [Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero] at hk
      rw [hk]; fin_cases b <;> simp [Nat.mul_add_mod_self_left]
  · rintro ⟨hx, hxk⟩ i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, Nat.testBit_succ,
        show (2 * m.val + b.val) / 2 = m.val by omega]
      exact hx i hik
    · rw [Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero, hxk]
      fin_cases b <;> simp [Nat.mul_add_mod_self_left]

private theorem dyadicBox_subdiv_indicator {d : ℕ} (k : Fin d → ℕ)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) (l₀ : Fin d) (k₀ : ℕ) (m₀ : Fin d → Fin (2 ^ k₀))
    (g : DyadicVec d) :
    (dyadicBox k m ∩ dyadicCube k₀ m₀).indicator (fun _ ↦ (1 : ℂ)) g =
      (dyadicBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ 0) ∩
        dyadicCube k₀ m₀).indicator (fun _ ↦ 1) g +
      (dyadicBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ 1) ∩
        dyadicCube k₀ m₀).indicator (fun _ ↦ 1) g := by
  have hsub : ∀ b : Fin 2,
      g ∈ dyadicBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ b) ↔
        g ∈ dyadicBox k m ∧ g l₀ (k l₀) = if b = 0 then 0 else 1 := fun b ↦ by
    have hcoord : ∀ l, g l ∈ CantorDyadicGroup.dyadicEnumCoset
        (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ b l) ↔
        g l ∈ CantorDyadicGroup.dyadicEnumCoset (k l) (m l) ∧
          (l = l₀ → g l₀ (k l₀) = if b = 0 then 0 else 1) := fun l ↦ by
      by_cases hl : l = l₀
      · subst hl; simp only [true_implies]
        exact mem_dyadicEnumCoset_subdiv (Function.update_self _ _ _) (m l) b _
          (subdivIdx_self _ _ _ _) (g l)
      · simp only [hl, false_implies, and_true]
        exact mem_dyadicEnumCoset_of_ne (Function.update_of_ne hl _ _)
          (subdivIdx_of_ne _ _ _ hl) (g l)
    simp only [mem_dyadicBox, hcoord]
    exact ⟨fun h ↦ ⟨fun l ↦ (h l).1, (h l₀).2 rfl⟩,
      fun ⟨hg, hv⟩ l ↦ ⟨hg l, fun hl ↦ hl ▸ hv⟩⟩
  by_cases hg : g ∈ dyadicBox k m ∩ dyadicCube k₀ m₀
  · rw [Set.indicator_of_mem hg]
    rcases zmod2_cases (g l₀ (k l₀)) with h0 | h1
    · have ha : g ∈ dyadicBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ 0) ∩
          dyadicCube k₀ m₀ := ⟨(hsub 0).mpr ⟨hg.1, by simpa using h0⟩, hg.2⟩
      have hb : g ∉ dyadicBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ 1) ∩
          dyadicCube k₀ m₀ := fun h ↦ by
        have h' := ((hsub 1).mp h.1).2; simp only [h0, (by decide : (1 : Fin 2) ≠ 0),
          ↓reduceIte] at h'; exact (by decide : (0 : ZMod 2) ≠ 1) h'
      rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, add_zero]
    · have ha : g ∉ dyadicBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ 0) ∩
          dyadicCube k₀ m₀ := fun h ↦ by
        have h' := ((hsub 0).mp h.1).2; simp only [h1, ↓reduceIte] at h'
        exact (by decide : (1 : ZMod 2) ≠ 0) h'
      have hb : g ∈ dyadicBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ 1) ∩
          dyadicCube k₀ m₀ := ⟨(hsub 1).mpr ⟨hg.1, by simpa using h1⟩, hg.2⟩
      rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, zero_add]
  · rw [Set.indicator_of_notMem hg,
      Set.indicator_of_notMem (by rintro ⟨h₁, h₂⟩; exact hg ⟨((hsub 0).mp h₁).1, h₂⟩),
      Set.indicator_of_notMem (by rintro ⟨h₁, h₂⟩; exact hg ⟨((hsub 1).mp h₁).1, h₂⟩),
      add_zero]

private theorem dyadicBox_indicator_const_on_cube {d : ℕ} {k : Fin d → ℕ}
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) {k₀ K : ℕ} (hk : ∀ l, k l ≤ K) (hk₀ : k₀ ≤ K)
    (m₀ : Fin d → Fin (2 ^ k₀)) (m' : Fin d → Fin (2 ^ K)) {g : DyadicVec d}
    (hg : g ∈ dyadicCube K m') :
    (dyadicBox k m ∩ dyadicCube k₀ m₀).indicator (fun _ ↦ (1 : ℂ)) g =
      (dyadicBox k m ∩ dyadicCube k₀ m₀).indicator (fun _ ↦ (1 : ℂ))
        (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m' l)) := by
  let rep : DyadicVec d := fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m' l)
  have hbit : ∀ l i, i < K → g l i = rep l i := fun l i hi ↦
    (CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp ((mem_dyadicCube.mp hg) l) i hi).trans
      (CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp
        (dyadicEnumRep_mem_dyadicEnumCoset K (m' l)) i hi).symm
  have hiff : g ∈ dyadicBox k m ∩ dyadicCube k₀ m₀ ↔ rep ∈ dyadicBox k m ∩ dyadicCube k₀ m₀ := by
    simp only [Set.mem_inter_iff, mem_dyadicBox, mem_dyadicCube,
      CantorDyadicGroup.mem_dyadicEnumCoset_iff]
    exact and_congr
      (forall_congr' fun l ↦ forall₂_congr fun i hi ↦ by rw [hbit l i (hi.trans_le (hk l))])
      (forall_congr' fun l ↦ forall₂_congr fun i hi ↦ by rw [hbit l i (hi.trans_le hk₀)])
  by_cases hmem : g ∈ dyadicBox k m ∩ dyadicCube k₀ m₀
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]

private noncomputable def restrictQuasimeasure {d : ℕ} (τ : Quasimeasure d) (k₀ : ℕ)
    (m₀ : Fin d → Fin (2 ^ k₀)) : Quasimeasure d where
  toBox k m := quasimeasureStepIntegral τ (max k₀ (Finset.univ.sup k))
    ((dyadicBox k m ∩ dyadicCube k₀ m₀).indicator (fun _ ↦ (1 : ℂ)))
  subdiv k m l₀ := by
    let k' := Function.update k l₀ (k l₀ + 1); let K := max k₀ (Finset.univ.sup k')
    have hk_le : ∀ l, k l ≤ K := fun l ↦
      (by by_cases hl : l = l₀ <;> simp [k', hl] : k l ≤ k' l).trans
        ((Finset.le_sup (Finset.mem_univ l)).trans (le_max_right _ _))
    have hk'_le : ∀ l, k' l ≤ K :=
      fun l ↦ (Finset.le_sup (Finset.mem_univ l)).trans (le_max_right _ _)
    rw [← quasimeasureStepIntegral_eq_of_le τ (max_le (le_max_left _ _)
        (Finset.sup_le fun l _ ↦ hk_le l)) (fun m' _ hg ↦ dyadicBox_indicator_const_on_cube m
          (fun l ↦ (Finset.le_sup (Finset.mem_univ l)).trans (le_max_right _ _))
          (le_max_left _ _) m₀ m' hg),
      ← quasimeasureStepIntegral_eq_of_le τ (le_rfl : K ≤ K) (fun m' _ hg ↦
        dyadicBox_indicator_const_on_cube (subdivIdx k m l₀ 0) hk'_le (le_max_left _ _) m₀ m' hg),
      ← quasimeasureStepIntegral_eq_of_le τ (le_rfl : K ≤ K) (fun m' _ hg ↦
        dyadicBox_indicator_const_on_cube (subdivIdx k m l₀ 1) hk'_le (le_max_left _ _) m₀ m' hg),
      ← quasimeasureStepIntegral_add]
    congr 1; ext g; exact dyadicBox_subdiv_indicator k m l₀ k₀ m₀ g

private theorem restrictQuasimeasure_toBox_of_subset {d : ℕ} (τ : Quasimeasure d) (k₀ : ℕ)
    (m₀ : Fin d → Fin (2 ^ k₀)) {k : Fin d → ℕ} {m : ∀ l : Fin d, Fin (2 ^ (k l))}
    (hsub : dyadicBox k m ⊆ dyadicCube k₀ m₀) :
    (restrictQuasimeasure τ k₀ m₀).toBox k m = τ.toBox k m := by
  dsimp only [restrictQuasimeasure]; rw [Set.inter_eq_left.mpr hsub]
  exact quasimeasureStepIntegral_indicator_dyadicBox_one τ
    (fun l ↦ (Finset.le_sup (Finset.mem_univ l)).trans (le_max_right _ _)) m

private theorem restrictQuasimeasure_toBox_of_disjoint {d : ℕ} (τ : Quasimeasure d) (k₀ : ℕ)
    (m₀ : Fin d → Fin (2 ^ k₀)) {k : Fin d → ℕ} {m : ∀ l : Fin d, Fin (2 ^ (k l))}
    (hdisj : Disjoint (dyadicBox k m) (dyadicCube k₀ m₀)) :
    (restrictQuasimeasure τ k₀ m₀).toBox k m = 0 := by
  dsimp only [restrictQuasimeasure]; rw [hdisj.inter_eq, Set.indicator_empty]
  exact quasimeasureStepIntegral_zero τ _

/-- Every point of `splitCubeBox e k₀ (fun a ↦ m₀ (e.symm (.inl a))) k ξ` lies in
`dyadicCube k₀ m₀` whenever `k₀ ≤ k` and `ξ b` lies in the `k₀`-coset of `m₀ (e.symm (.inr b))`. -/
theorem splitCubeBox_subset_dyadicCube {d m : ℕ} {e : Fin d ≃ Fin (d - m) ⊕ Fin m}
    {k₀ k : ℕ} (hk : k₀ ≤ k) {m₀ : Fin d → Fin (2 ^ k₀)} {ξ : Fin m → CantorDyadicGroup}
    (hξ : ∀ b : Fin m, ξ b ∈ CantorDyadicGroup.dyadicEnumCoset k₀ (m₀ (e.symm (.inr b)))) :
    splitCubeBox e k₀ (fun a ↦ m₀ (e.symm (.inl a))) k ξ ⊆ dyadicCube k₀ m₀ := by
  intro g hg; rw [mem_splitCubeBox] at hg; rw [mem_dyadicCube]; intro l
  rcases hl : e l with a | b
  · simpa [e.symm_apply_eq.mpr hl.symm] using hg.1 a
  · have hb_k₀ := CantorDyadicGroup.dyadicCoset_antitone (ξ b) hk (hg.2 b)
    dsimp only at hb_k₀
    have hmem := hξ b
    rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hmem ⊢
    rw [← CantorDyadicGroup.dyadicCoset_eq_iff.mpr hmem] at hb_k₀
    simpa [e.symm_apply_eq.mpr hl.symm] using hb_k₀

/-- Cube-localized version of Lemma 5 (`lem-5`): when `0 < (τ.onCube k₀ m₀).re`, `ξ` from
Lemma 5 can be chosen inside the `m₀`-cosets on the `.inr` coordinates. -/
theorem lem_5_in_cube {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (τ : Quasimeasure d)
    (k₀ : ℕ) (m₀ : Fin d → Fin (2 ^ k₀)) (hpos : 0 < (τ.onCube k₀ m₀).re) :
    ∃ ξ : Fin m → CantorDyadicGroup,
      (∀ b : Fin m, ξ b ∈ CantorDyadicGroup.dyadicEnumCoset k₀ (m₀ (e.symm (.inr b)))) ∧
      ∀ k ≥ k₀, (τ.onCube k₀ m₀).re / (2 : ℝ) ^ (m * (k - k₀)) ≤
        ‖τ.toBox (splitBoxRank e k₀ k) (splitBoxIdx e m₀ k ξ)‖ := by
  let τ₀ := restrictQuasimeasure τ k₀ m₀
  have hτ₀_cube : τ₀.onCube k₀ m₀ = τ.onCube k₀ m₀ := by
    rw [Quasimeasure.onCube_def, Quasimeasure.onCube_def]
    exact restrictQuasimeasure_toBox_of_subset τ k₀ m₀ (by rw [dyadicCube_def])
  obtain ⟨ξ, hξ⟩ := lem_5 e τ₀ k₀ m₀
  have hξ_mem : ∀ b : Fin m,
      ξ b ∈ CantorDyadicGroup.dyadicEnumCoset k₀ (m₀ (e.symm (.inr b))) := fun b ↦ by
    by_contra hnot
    have hdisj : Disjoint (dyadicBox (splitBoxRank e k₀ k₀) (splitBoxIdx e m₀ k₀ ξ))
        (dyadicCube k₀ m₀) := by
      rw [Set.disjoint_left]; intro g hg_box hg_cube
      have hg1 := (mem_dyadicBox.mp hg_box) (e.symm (.inr b))
      rw [mem_dyadicEnumCoset_of_ne (splitBoxRank_of_inr e (e.apply_symm_apply (.inr b)))
        (by rw [splitBoxIdx_def, e.apply_symm_apply (.inr b)]),
        dyadicEnumCoset_dyadicCosetIdx] at hg1
      have hg2 := (mem_dyadicCube.mp hg_cube) (e.symm (.inr b))
      have hξ_in : ξ b ∈ CantorDyadicGroup.dyadicCoset k₀ (g (e.symm (.inr b))) := by
        rw [← CantorDyadicGroup.dyadicCoset_eq_iff.mpr hg1]
        exact CantorDyadicGroup.self_mem_dyadicCoset _ _
      rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hg2 hnot
      rw [← CantorDyadicGroup.dyadicCoset_eq_iff.mpr hg2] at hξ_in
      exact hnot hξ_in
    have hle := (hξ k₀ le_rfl).2
    rw [restrictQuasimeasure_toBox_of_disjoint τ k₀ m₀ hdisj, norm_zero, hτ₀_cube,
      Nat.sub_self, mul_zero, pow_zero, div_one] at hle
    exact not_le_of_gt hpos hle
  refine ⟨ξ, hξ_mem, fun k hk ↦ ?_⟩
  have hsub : dyadicBox (splitBoxRank e k₀ k) (splitBoxIdx e m₀ k ξ) ⊆ dyadicCube k₀ m₀ := by
    rw [← splitCubeBox_eq_dyadicBox]; exact splitCubeBox_subset_dyadicCube hk hξ_mem
  have hle := (hξ k hk).2
  rwa [hτ₀_cube, restrictQuasimeasure_toBox_of_subset τ k₀ m₀ hsub] at hle

/-- Support of a scalar multiple `u • τ` is contained in `quasimeasureSupp τ`. -/
theorem quasimeasureSupp_smul_subset {d : ℕ} (u : ℂ) (τ : Quasimeasure d) :
    quasimeasureSupp (u • τ) ⊆ quasimeasureSupp τ := by
  intro g hg; rw [quasimeasureSupp_def, Set.mem_compl_iff] at hg ⊢
  intro hnot; apply hg; simp only [Set.mem_iUnion] at hnot ⊢
  obtain ⟨r, mr, hr, hg_r⟩ := hnot
  exact ⟨r, mr, fun r' mr' hsub ↦ by rw [Quasimeasure.onCube_smul, hr r' mr' hsub, mul_zero], hg_r⟩

/-- Scaling a Walsh series preserves convergence over cubes to `0`. -/
theorem convergesOverCubesTo_smul {d : ℕ} (u : ℂ) {c : WalshSeries d} {g : DyadicVec d}
    (hc : ConvergesOverCubesTo c g 0) : ConvergesOverCubesTo (u • c) g 0 := by
  rw [convergesOverCubesTo_iff]
  have hsum : ∀ n : ℕ, cubicPartialSum (u • c) n g = u * cubicPartialSum c n g := fun n ↦ by
    simp only [cubicPartialSum_def, partialSum_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum]
  simp_rw [hsum]; simpa using tendsto_const_nhds.mul (convergesOverCubesTo_iff.mp hc)

/-! ### Partial Dirichlet sets `WD^{d-m}(2^K 1) × G^m` and Theorem 3 (`th-3-1`) -/

/-- Partial Dirichlet set `WD^{d-m}(2^K 1) × G^m` along the coordinate split `e`. -/
def partialDirichletTwoPowSet {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (K : ℕ → ℕ) : Set (DyadicVec d) :=
  {g : DyadicVec d | (fun a ↦ g (e.symm (.inl a))) ∈ dirichletSet (fun i _ ↦ 2 ^ K i)}

theorem partialDirichletTwoPowSet_def {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (K : ℕ → ℕ) :
    partialDirichletTwoPowSet e K =
      {g : DyadicVec d | (fun a ↦ g (e.symm (.inl a))) ∈ dirichletSet (fun i _ ↦ 2 ^ K i)} := by
  unfold partialDirichletTwoPowSet; rfl

@[simp]
theorem mem_partialDirichletTwoPowSet {d m : ℕ} {e : Fin d ≃ Fin (d - m) ⊕ Fin m}
    {K : ℕ → ℕ} {g : DyadicVec d} :
    g ∈ partialDirichletTwoPowSet e K ↔
      ∀ i : ℕ, walshVec (fun _ : Fin (d - m) ↦ 2 ^ K i) (fun a ↦ g (e.symm (.inl a))) = 1 := by
  rw [partialDirichletTwoPowSet_def, Set.mem_ofPred_eq, mem_dirichletSet]

theorem partialDirichletTwoPowSet_isClosed {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (K : ℕ → ℕ) : IsClosed (partialDirichletTwoPowSet e K) := by
  rw [show partialDirichletTwoPowSet e K =
      (fun g : DyadicVec d ↦ (fun a ↦ g (e.symm (.inl a)))) ⁻¹'
        dirichletSet (fun i _ ↦ 2 ^ K i) by ext g; simp [partialDirichletTwoPowSet_def]]
  exact (dirichletSet_isClosed _).preimage (continuous_pi fun a ↦ continuous_apply _)

private theorem measure_pi_pos_of_isOpen_nonempty {κ : Type*} [Fintype κ]
    {S : Set (κ → CantorDyadicGroup)} (hS_open : IsOpen S) (hS_ne : S.Nonempty) :
    0 < Measure.pi (fun _ : κ ↦ CantorDyadicGroup.haar) S := by
  obtain ⟨y, hy⟩ := hS_ne; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open y hy
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hpow_lt : (2 : ℝ)⁻¹ ^ (r + 1) < ε := by
    rw [pow_succ']; nlinarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) r]
  let B := Set.univ.pi fun z ↦ CantorDyadicGroup.dyadicCoset (r + 1) (y z)
  have hB_pos : 0 < Measure.pi (fun _ : κ ↦ CantorDyadicGroup.haar) B := by
    rw [Measure.pi_pi]; simp only [CantorDyadicGroup.haar_dyadicCoset, Finset.prod_const]
    exact ENNReal.pow_pos (ENNReal.pow_pos (by simp) _) _
  exact lt_of_lt_of_le hB_pos (measure_mono fun w hw ↦ hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro z; rw [dist_comm]
    exact lt_of_le_of_lt (CantorDyadicGroup.dist_le_of_mem_dyadicCoset (hw z (Set.mem_univ z)))
      hpow_lt))

/-- Every slice of `(dyadicSetCoset (partialDirichletTwoPowSet e K) x)ᶜ` along any split `e'`
having at least one `e.symm (.inl a₀)` coordinate in `ι₁` has positive product Haar measure when
`K` is unbounded (`∀ M, ∃ i, M ≤ K i`). -/
theorem partialDirichletTwoPowSet_slice_pos {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    {K : ℕ → ℕ} (hK : ∀ M : ℕ, ∃ i : ℕ, M ≤ K i) (x : DyadicVec d)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂] (e' : Fin d ≃ ι₁ ⊕ ι₂)
    (a₀ : Fin (d - m)) (i₀ : ι₁) (hcoord : e.symm (.inl a₀) = e'.symm (.inl i₀))
    (sΔ : ℕ) (mΔ : ι₁ → Fin (2 ^ sΔ)) (ξ : ι₂ → CantorDyadicGroup) (J : Finset ι₂) :
    0 < Measure.pi (fun _ : ι₁ ⊕ ↥J ↦ CantorDyadicGroup.haar)
      {y : ι₁ ⊕ ↥J → CantorDyadicGroup |
        (∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
        (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
        combine e' (fun a ↦ y (.inl a))
          (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈
          (dyadicSetCoset (partialDirichletTwoPowSet e K) x)ᶜ} := by
  classical
  let φ : (ι₁ ⊕ ↥J → CantorDyadicGroup) → DyadicVec d := fun y ↦
    combine e' (fun a ↦ y (.inl a)) (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b)
  have hφ_cont : Continuous φ := continuous_pi fun l ↦ by
    rcases hl : e' l with a | b
    · simpa [φ, combine_apply, hl] using continuous_apply (.inl a : ι₁ ⊕ ↥J)
    · by_cases hb : b ∈ J
      · simpa [φ, combine_apply, hl, hb] using continuous_apply (.inr ⟨b, hb⟩ : ι₁ ⊕ ↥J)
      · simp [φ, combine_apply, hl, hb, continuous_const]
  let Box : Set (ι₁ ⊕ ↥J → CantorDyadicGroup) := Set.univ.pi (Sum.elim
    (fun a ↦ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a))
    (fun b : ↥J ↦ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)))
  have hBox_open : IsOpen Box := isOpen_set_pi Set.finite_univ fun z _ ↦ by
    cases z with
    | inl a =>
      rw [Sum.elim_inl, CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
      exact CantorDyadicGroup.isOpen_dyadicCoset _ _
    | inr b => exact CantorDyadicGroup.isOpen_dyadicCoset _ _
  let U := (dyadicSetCoset (partialDirichletTwoPowSet e K) x)ᶜ
  have hS_eq : {y : ι₁ ⊕ ↥J → CantorDyadicGroup |
      (∀ a : ι₁, y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
      (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧ φ y ∈ U} =
      Box ∩ φ ⁻¹' U := by ext y; simp [Box, Set.mem_univ]; tauto
  let y₀ : ι₁ ⊕ ↥J → CantorDyadicGroup := fun z ↦ match z with
    | .inl a => CantorDyadicGroup.dyadicEnumRep sΔ (mΔ a) | .inr b => ξ b.1
  have hy₀_box : y₀ ∈ Box := fun z _ ↦ by
    cases z with
    | inl a => exact dyadicEnumRep_mem_dyadicEnumCoset sΔ (mΔ a)
    | inr b => exact CantorDyadicGroup.self_mem_dyadicCoset sΔ (ξ b.1)
  obtain ⟨i, hi⟩ := hK sΔ
  have hS_ne : (Box ∩ φ ⁻¹' U).Nonempty := by
    by_cases hy₀U : φ y₀ ∈ U
    · exact ⟨y₀, hy₀_box, hy₀U⟩
    · let y₁ := Function.update y₀ (.inl i₀) (y₀ (.inl i₀) + dyadicGen (K i))
      have hy₁_box : y₁ ∈ Box := fun z _ ↦ by
        cases z with
        | inl a =>
          by_cases ha : a = i₀
          · subst ha; simp only [y₁, Sum.elim_inl, Function.update_self]
            rw [CantorDyadicGroup.mem_dyadicEnumCoset_iff]; intro j hj
            simpa [y₀, dyadicGen_apply, show j ≠ K i by omega] using
              CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp
                (dyadicEnumRep_mem_dyadicEnumCoset sΔ (mΔ a)) j hj
          · simpa [y₁, Function.update_of_ne (fun h ↦ ha (Sum.inl.inj h))] using
              hy₀_box (.inl a) (Set.mem_univ _)
        | inr b =>
          simpa [y₁, Function.update_of_ne (by simp : (.inr b : ι₁ ⊕ ↥J) ≠ .inl i₀)] using
            hy₀_box (.inr b) (Set.mem_univ _)
      have hφ_diff : ∀ a : Fin (d - m), φ y₁ (e.symm (.inl a)) =
          φ y₀ (e.symm (.inl a)) + if a = a₀ then dyadicGen (K i) else 0 := fun a ↦ by
        by_cases ha : a = a₀
        · subst ha; simp [φ, combine_apply, show e' (e.symm (.inl a)) = .inl i₀ by
            rw [hcoord, e'.apply_symm_apply], y₁]
        · have hl_ne : e.symm (.inl a) ≠ e'.symm (.inl i₀) := fun h ↦ ha (Sum.inl.inj
            (e.symm.injective (h.trans hcoord.symm)))
          rcases hl' : e' (e.symm (.inl a)) with a' | b'
          · have ha' : (.inl a' : ι₁ ⊕ ↥J) ≠ .inl i₀ := fun h ↦ hl_ne (by
              rw [← e'.symm_apply_apply (e.symm (.inl a)), hl', Sum.inl.inj h])
            dsimp only [φ, y₁]
            rw [combine_apply, hl', Sum.elim_inl, combine_apply, hl', Sum.elim_inl,
              Function.update_of_ne ha']; simp [ha]
          · simp [φ, combine_apply, hl', y₁, ha]
      have hy₀_mem : φ y₀ ∈ dyadicSetCoset (partialDirichletTwoPowSet e K) x := by
        simpa [U] using hy₀U
      rw [mem_dyadicSetCoset, mem_partialDirichletTwoPowSet] at hy₀_mem
      refine ⟨y₁, hy₁_box, ?_⟩; change φ y₁ ∈ U
      rw [Set.mem_compl_iff, mem_dyadicSetCoset, mem_partialDirichletTwoPowSet]; intro hmem
      have h1 := hmem i
      have hvec : (fun a : Fin (d - m) ↦ (φ y₁ + x) (e.symm (.inl a))) =
          (fun a : Fin (d - m) ↦ (φ y₀ + x) (e.symm (.inl a))) +
            (fun a : Fin (d - m) ↦ if a = a₀ then dyadicGen (K i) else 0) := by
        ext a; simp [Pi.add_apply, hφ_diff a]; abel
      rw [hvec, walshVec_add, hy₀_mem i, one_mul] at h1
      have hflip : walshVec (fun _ : Fin (d - m) ↦ 2 ^ K i)
          (fun a : Fin (d - m) ↦ if a = a₀ then dyadicGen (K i) else 0) = -1 := by
        rw [walshVec_def, Finset.prod_eq_single a₀ _ (fun h ↦ absurd (Finset.mem_univ a₀) h)]
        · have hv1 : (1 : ZMod 2).val = 1 := rfl
          simp [CantorDyadicGroup.walsh_two_pow, dyadicGen_apply, hv1]
        · intro a _ ha; simp [ha]
      rw [hflip] at h1; norm_num at h1
  rw [hS_eq]
  exact measure_pi_pos_of_isOpen_nonempty (hBox_open.inter
    ((dyadicSetCoset_isClosed (partialDirichletTwoPowSet_isClosed e K) x).isOpen_compl.preimage
      hφ_cont)) hS_ne

/-- Localized Theorem 3 (`th-3-1`) on a dyadic cube `dyadicCube k₀ m₀` and coset shift `x`:
if `m < d`, `K` is unbounded, `τ.onCube k₀ m₀ ≠ 0`, `supp τ ∩ Δ₀ ⊆ WD^{d-m}(2^K 1) ⊕ x`, and `c`
converges over cubes to `0` on `Δ₀ \ (WD^{d-m}(2^K 1) ⊕ x)`, then `False`. -/
theorem th_3_1_local {d m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    {K : ℕ → ℕ} (hK : ∀ M : ℕ, ∃ i : ℕ, M ≤ K i) (x : DyadicVec d)
    (c : WalshSeries d) (k₀ : ℕ) (m₀ : Fin d → Fin (2 ^ k₀))
    (hne : (generatedQuasimeasure c).onCube k₀ m₀ ≠ 0)
    (hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (partialDirichletTwoPowSet e K) x)
    (hconv : ∀ g ∈ dyadicCube k₀ m₀ \ dyadicSetCoset (partialDirichletTwoPowSet e K) x,
      ConvergesOverCubesTo c g 0) :
    False := by
  classical
  let u := ((generatedQuasimeasure c).onCube k₀ m₀)⁻¹
  let c' := u • c; let τ' := generatedQuasimeasure c'
  have hτ'_eq : τ' = u • generatedQuasimeasure c := generatedQuasimeasure_smul u c
  have hτ'_cube : τ'.onCube k₀ m₀ = 1 := by
    rw [hτ'_eq, Quasimeasure.onCube_smul, inv_mul_cancel₀ hne]
  have hτ'_pos : (0 : ℝ) < (τ'.onCube k₀ m₀).re := by rw [hτ'_cube]; simp
  have hsupp' : quasimeasureSupp τ' ⊆ quasimeasureSupp (generatedQuasimeasure c) :=
    hτ'_eq ▸ quasimeasureSupp_smul_subset u _
  obtain ⟨ξ, hξ_mem, hlem5⟩ := lem_5_in_cube e τ' k₀ m₀ hτ'_pos
  let mΔ : Fin (d - m) → Fin (2 ^ k₀) := fun a ↦ m₀ (e.symm (.inl a))
  let A := dyadicCube k₀ m₀ ∩ (dyadicSetCoset (partialDirichletTwoPowSet e K) x)ᶜ
  have hA_meas : MeasurableSet A := (dyadicCube_measurableSet k₀ m₀).inter
    (dyadicSetCoset_measurableSet (partialDirichletTwoPowSet_isClosed e K) x).compl
  have hconvA : ∀ g ∈ A, ∃ L : ℂ,
      Tendsto (fun k : ℕ ↦ cubicPartialSum c' (2 ^ k) g) atTop (𝓝 L) ∧
      ∀ s : ℕ, Tendsto (fun k : ℕ ↦ cubicPartialSum c' (2 ^ k + 2 ^ s) g) atTop (𝓝 L) :=
    fun g hg ↦ let hg' := convergesOverCubesTo_iff.mp (convergesOverCubesTo_smul u (hconv g hg))
      ⟨0, hg'.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)), fun s ↦
        hg'.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ _)
          (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)))⟩
  have hslice : ∀ J : Finset (Fin m),
      0 < Measure.pi (fun _ : Fin (d - m) ⊕ ↥J ↦ CantorDyadicGroup.haar)
        {y : Fin (d - m) ⊕ ↥J → CantorDyadicGroup |
          (∀ a : Fin (d - m), y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset k₀ (mΔ a)) ∧
          (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset k₀ (ξ b.1)) ∧
          combine e (fun a ↦ y (.inl a))
            (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ A} := fun J ↦ by
    convert partialDirichletTwoPowSet_slice_pos e hK x e ⟨0, Nat.sub_pos_of_lt hm⟩
      ⟨0, Nat.sub_pos_of_lt hm⟩ rfl k₀ mΔ ξ J using 2
    ext y; simp only [Set.mem_ofPred_eq, A, Set.mem_inter_iff]
    refine ⟨fun ⟨ha, hb, _, hc⟩ ↦ ⟨ha, hb, hc⟩, fun ⟨ha, hb, hc⟩ ↦
      ⟨ha, hb, mem_dyadicCube.mpr fun l ↦ ?_, hc⟩⟩
    rcases hl : e l with a | b
    · simpa [combine_apply, hl, mΔ, e.symm_apply_eq.mpr hl.symm] using ha a
    · have hξb := hξ_mem b; rw [e.symm_apply_eq.mpr hl.symm] at hξb
      rw [combine_apply, hl, Sum.elim_inr]; split_ifs with hmem
      · rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hξb ⊢
        rw [CantorDyadicGroup.dyadicCoset_eq_iff.mpr hξb]; exact hb ⟨b, hmem⟩
      · exact hξb
  have : Nonempty (Fin (d - m)) := ⟨⟨0, Nat.sub_pos_of_lt hm⟩⟩
  have h21 := th_2_1_fintype e c' hA_meas hconvA k₀ mΔ ξ hslice
  simp only [Fintype.card_fin] at h21
  let ψ : ℕ → ℕ := fun j ↦ Classical.choose (hK (max k₀ j))
  have hψ_ge : ∀ j : ℕ, max k₀ j ≤ K (ψ j) := fun j ↦ Classical.choose_spec (hK (max k₀ j))
  have h21_sub := h21.comp
    (tendsto_atTop_mono (fun j ↦ le_trans (le_max_right k₀ j) (hψ_ge j)) tendsto_id)
  have hnorm_ge : ∀ j : ℕ, (2 : ℝ) ^ (m * k₀) ≤
      ‖(2 : ℂ) ^ (m * K (ψ j)) *
        quasimeasureStepIntegral τ' (max k₀ (K (ψ j) + 1))
          ((splitCubeBox e k₀ mΔ (K (ψ j)) ξ).indicator
            (fun g ↦ ∏ a : Fin (d - m),
              (CantorDyadicGroup.rademacher (K (ψ j)) (g (e.symm (.inl a))) : ℂ)))‖ := fun j ↦ by
    let kj := K (ψ j); have hkj_ge : k₀ ≤ kj := le_trans (le_max_left k₀ j) (hψ_ge j)
    let wj := walshVec (fun _ : Fin (d - m) ↦ 2 ^ kj) (fun a ↦ x (e.symm (.inl a)))
    let nj := combine e (fun _ ↦ 2 ^ kj) (fun _ ↦ 0)
    have hnj_lt : ∀ l : Fin d, nj l < 2 ^ max k₀ (kj + 1) := fun l ↦ by
      rcases hl : e l with a | b
      · simp only [nj, combine_apply, hl, Sum.elim_inl]
        exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self kj))
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      · simp only [nj, combine_apply, hl, Sum.elim_inr]; positivity
    have hrad_eq_walsh : ∀ g : DyadicVec d,
        (∏ a : Fin (d - m), (CantorDyadicGroup.rademacher kj (g (e.symm (.inl a))) : ℂ)) =
        walshVec nj g := fun g ↦ by
      rw [walshVec_def, Fintype.prod_equiv e _ (Sum.elim
        (fun a ↦ (CantorDyadicGroup.rademacher kj (g (e.symm (.inl a))) : ℂ)) (fun _ ↦ 1))
        (fun l ↦ by
          rcases hl : e l with a | b <;>
            simp [nj, combine_apply, hl, e.symm_apply_eq.mpr hl.symm,
              CantorDyadicGroup.rademacher_def]),
        Fintype.prod_sum_type]; simp
    have hlem4 : wj * quasimeasureStepIntegral τ' (max k₀ (kj + 1))
        ((splitCubeBox e k₀ mΔ kj ξ).indicator (fun g ↦ ∏ a : Fin (d - m),
          (CantorDyadicGroup.rademacher kj (g (e.symm (.inl a))) : ℂ))) =
        τ'.toBox (splitBoxRank e k₀ kj) (splitBoxIdx e m₀ kj ξ) := by
      simp_rw [hrad_eq_walsh]; rw [← quasimeasureStepIntegral_smul]
      have hind_smul : (fun g ↦ wj * (splitCubeBox e k₀ mΔ kj ξ).indicator (walshVec nj) g) =
          (dyadicBox (splitBoxRank e k₀ kj) (splitBoxIdx e m₀ kj ξ)).indicator
            (fun g ↦ wj * walshVec nj g) := by
        ext g; rw [← splitCubeBox_eq_dyadicBox e m₀ kj ξ]
        simp only [Set.indicator_apply, mΔ]; split_ifs <;> simp
      rw [hind_smul]
      refine lem_4_of_const τ' (fun l ↦ by
        cases hl : e l with
        | inl a => rw [splitBoxRank_of_inl e hl]; exact le_max_left _ _
        | inr b =>
          rw [splitBoxRank_of_inr e hl]; exact le_trans (Nat.le_succ kj) (le_max_right _ _))
        (splitBoxIdx e m₀ kj ξ) (fun g ↦ wj * walshVec nj g)
        (fun m' _ hg ↦ by rw [walshVec_const_on_dyadicCube hnj_lt m' hg]) (fun g hg ↦ ?_)
      rw [← splitCubeBox_eq_dyadicBox e m₀ kj ξ] at hg
      have hg_coset := hsupp ⟨hsupp' hg.1, splitCubeBox_subset_dyadicCube hkj_ge hξ_mem hg.2⟩
      rw [mem_dyadicSetCoset, mem_partialDirichletTwoPowSet] at hg_coset
      have hg_eq := hg_coset (ψ j)
      rw [show (fun a : Fin (d - m) ↦ (g + x) (e.symm (.inl a))) =
        (fun a ↦ g (e.symm (.inl a))) + (fun a ↦ x (e.symm (.inl a))) from rfl,
        walshVec_add] at hg_eq
      have hwal_eq : walshVec nj g =
          walshVec (fun _ : Fin (d - m) ↦ 2 ^ kj) (fun a ↦ g (e.symm (.inl a))) := by
        rw [← hrad_eq_walsh g, walshVec_def]
        exact Finset.prod_congr rfl fun a _ ↦ by rw [CantorDyadicGroup.rademacher_def]
      rw [hwal_eq, mul_comm, hg_eq]
    have hnorm_eq : ‖(2 : ℂ) ^ (m * kj) * quasimeasureStepIntegral τ' (max k₀ (kj + 1))
        ((splitCubeBox e k₀ mΔ kj ξ).indicator (fun g ↦ ∏ a : Fin (d - m),
          (CantorDyadicGroup.rademacher kj (g (e.symm (.inl a))) : ℂ)))‖ =
        (2 : ℝ) ^ (m * kj) * ‖τ'.toBox (splitBoxRank e k₀ kj) (splitBoxIdx e m₀ kj ξ)‖ := by
      rw [← hlem4, norm_mul, norm_mul, norm_walshVec, one_mul, norm_pow, Complex.norm_ofNat]
    rw [hnorm_eq]
    have h5 := hlem5 kj hkj_ge; rw [hτ'_cube, Complex.one_re] at h5
    have hmul := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m * kj))
    have hpow_eq : (2 : ℝ) ^ (m * kj) * (1 / (2 : ℝ) ^ (m * (kj - k₀))) = (2 : ℝ) ^ (m * k₀) := by
      rw [show m * kj = m * k₀ + m * (kj - k₀) by rw [← Nat.mul_add, Nat.add_sub_of_le hkj_ge],
        pow_add, mul_one_div, mul_div_cancel_right₀ _ (by positivity)]
    exact hpow_eq.symm.le.trans hmul
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mp h21_sub) (Filter.Eventually.of_forall hnorm_ge))
    (not_le_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m * k₀)))

/-- Theorem 3 (`th-3-1`): for `m < d` and unbounded `K : ℕ → ℕ`, `WD^{d-m}(2^K 1) × G^m` is a
uniqueness set for convergence over cubes. -/
theorem th_3_1 {d m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    {K : ℕ → ℕ} (hK : ∀ M : ℕ, ∃ i : ℕ, M ≤ K i) :
    IsCubeUniquenessSet (partialDirichletTwoPowSet e K) := by
  rw [isCubeUniquenessSet_iff]; intro c hc n; by_contra hcn
  have hτ : generatedQuasimeasure c ≠ 0 := fun h0 ↦
    hcn (by have hc0 : c = 0 := generatedQuasimeasure_injective (by simpa using h0); simp [hc0])
  obtain ⟨k₀, m₀, hne⟩ := exists_dyadicCube_onCube_ne_zero hτ
  have hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (partialDirichletTwoPowSet e K) 0 := fun g hg ↦ by
    rw [mem_dyadicSetCoset, add_zero]
    exact quasimeasureSupp_subset_of_isClosed (partialDirichletTwoPowSet_isClosed e K) hc hg.1
  exact th_3_1_local hm e hK 0 c k₀ m₀ hne hsupp fun g hg ↦
    hc g (by simpa [mem_dyadicSetCoset] using hg.2)

/-- Counterexample showing `WD^{d-m}(2^K 1) × G^m` fails to be a uniqueness set when `K` is
bounded (for any constant sequence `K = fun _ ↦ k₀`, including `k₀ ≥ 1`). -/
theorem th_3_1_bounded_counterexample {d m : ℕ} (hm : m < d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (k₀ : ℕ) :
    ¬ IsCubeUniquenessSet (partialDirichletTwoPowSet e (fun _ ↦ k₀)) := by
  classical
  rw [isCubeUniquenessSet_iff]; intro hU
  let n₁ : Fin d → ℕ := combine e (fun _ ↦ 2 ^ k₀) (fun _ ↦ 0)
  have hn₁_ne : n₁ ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (e.symm (.inl ⟨0, Nat.sub_pos_of_lt hm⟩))
    simp [n₁] at hval
  let c : WalshSeries d := fun n ↦ if n = 0 ∨ n = n₁ then 1 else 0
  have hconv :
      ∀ g ∉ partialDirichletTwoPowSet e (fun _ ↦ k₀), ConvergesOverCubesTo c g 0 := by
    intro g hg; rw [mem_partialDirichletTwoPowSet] at hg; push Not at hg; obtain ⟨_, hg_ne⟩ := hg
    have hwal_neg :
        walshVec (fun _ : Fin (d - m) ↦ 2 ^ k₀) (fun a ↦ g (e.symm (.inl a))) = -1 :=
      (walshVec_eq_one_or_neg_one _ _).resolve_left hg_ne
    rw [convergesOverCubesTo_iff, tendsto_atTop_nhds]; intro U hU0 _
    refine ⟨2 ^ k₀ + 1, fun N hN ↦ ?_⟩
    have hsum : cubicPartialSum c N g = 0 := by
      simp only [cubicPartialSum_def, partialSum_def]
      have hpair_sub : ({0, n₁} : Finset (Fin d → ℕ)) ⊆
          Fintype.piFinset (fun _ : Fin d ↦ Finset.range N) := fun n hn ↦ by
        rcases Finset.mem_insert.mp hn with rfl | hn'
        · exact Fintype.mem_piFinset.mpr fun _ ↦
            Finset.mem_range.mpr (by rw [Pi.zero_apply]; exact Nat.zero_lt_of_lt hN)
        · rw [Finset.mem_singleton.mp hn']
          refine Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr ?_
          rcases hl : e l with a | b <;> simp only [n₁, combine_apply, hl, Sum.elim_inl,
            Sum.elim_inr]
          · exact hN
          · exact Nat.zero_lt_of_lt hN
      rw [← Finset.sum_subset hpair_sub (fun n _ hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [c, hn.1, hn.2]),
        Finset.sum_pair hn₁_ne.symm]
      have hwal_n₁ : walshVec n₁ g =
          walshVec (fun _ : Fin (d - m) ↦ 2 ^ k₀) (fun a ↦ g (e.symm (.inl a))) := by
        rw [walshVec_def, walshVec_def, Fintype.prod_equiv e _ (Sum.elim
          (fun a ↦ (CantorDyadicGroup.walsh (2 ^ k₀) (g (e.symm (.inl a))) : ℂ)) (fun _ ↦ 1))
          (fun l ↦ by rcases hl : e l with a | b <;>
            simp [n₁, combine_apply, hl, e.symm_apply_eq.mpr hl.symm]),
          Fintype.prod_sum_type]; simp
      have h0eq : (0 : Fin d → ℕ) = fun _ ↦ 0 := rfl
      simp [c, hwal_n₁, hwal_neg, h0eq]
    simpa [hsum] using hU0
  have hc0 := hU c hconv 0; simp [c] at hc0

/-- Counterexample showing `WD^{d-m}(2^K 1) × G^m` fails to be a uniqueness set for the constant
positive sequence `K = fun _ ↦ 1` (`k_i ∈ ℕ = {1, 2, ...}` under `Kazakova.tex:131,951`). -/
theorem th_3_1_const_one_counterexample {d m : ℕ} (hm : m < d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    ¬ IsCubeUniquenessSet (partialDirichletTwoPowSet e (fun _ ↦ 1)) :=
  th_3_1_bounded_counterexample hm e 1

/-! ### Full-dimensional Dirichlet sets `WD^d(N 1)` and Theorem 4 (`th-3-5`) -/

/-- For `0 < d`, `∀ i, 0 < N i`, and `N` satisfying property P (`∀ q, ∀ᶠ i, 2^q ∣ N i`), the
complement of any coset of `WD^d(N 1)` meets every dyadic cube in positive Haar measure. -/
theorem dirichletSet_sdiff_pos {d : ℕ} (hd : 0 < d) {N : ℕ → ℕ} (hN_pos : ∀ i, 0 < N i)
    (hN_P : ∀ q : ℕ, ∀ᶠ i in atTop, 2 ^ q ∣ N i) (x : DyadicVec d)
    (s : ℕ) (m : Fin d → Fin (2 ^ s)) :
    0 < dyadicVecHaar d (dyadicCube s m \ dyadicSetCoset (dirichletSet (fun i _ ↦ N i)) x) := by
  classical
  let U := dyadicCube s m \ dyadicSetCoset (dirichletSet (fun i _ ↦ N i)) x
  have hU_open : IsOpen U := (dyadicCube_isOpen s m).inter
    (dyadicSetCoset_isClosed (dirichletSet_isClosed _) x).isOpen_compl
  obtain ⟨i, hi⟩ := (hN_P s).exists
  let g₀ : DyadicVec d := fun l ↦ CantorDyadicGroup.dyadicEnumRep s (m l)
  have hg₀_cube : g₀ ∈ dyadicCube s m :=
    mem_dyadicCube.mpr fun l ↦ dyadicEnumRep_mem_dyadicEnumCoset s (m l)
  have hU_ne : U.Nonempty := by
    by_cases hg₀U : g₀ ∈ U
    · exact ⟨g₀, hg₀U⟩
    · have hg₀_coset : g₀ ∈ dyadicSetCoset (dirichletSet (fun i _ ↦ N i)) x := by
        by_contra hnot; exact hg₀U ⟨hg₀_cube, hnot⟩
      rw [mem_dyadicSetCoset, mem_dirichletSet] at hg₀_coset
      let k := Nat.log 2 (N i); have hN_ne : N i ≠ 0 := (hN_pos i).ne'
      have hk_lt : N i < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N i)
      have hsk : s ≤ k := by
        by_contra hlt; have hk1 : k + 1 ≤ s := by omega
        have hle := Nat.le_of_dvd (hN_pos i) (dvd_trans (Nat.pow_dvd_pow 2 hk1) hi); omega
      have hbit : (N i / 2 ^ k) % 2 = 1 := by
        have h2k : 0 < 2 ^ k := by positivity
        have hdiv : N i / 2 ^ k = 1 := Nat.le_antisymm
          (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2k).mpr
            (by rw [pow_succ'] at hk_lt; linarith)))
          ((Nat.le_div_iff_mul_le h2k).mpr (by simpa using Nat.pow_log_le_self 2 hN_ne))
        rw [hdiv]
      let l₀ : Fin d := ⟨0, hd⟩; let σ : Fin d → ZMod 2 := fun l ↦ if l = l₀ then 1 else 0
      let g₁ : DyadicVec d := g₀ + dyadicGenVec k σ
      have hg₁_cube : g₁ ∈ dyadicCube s m := by
        rw [mem_dyadicCube]; intro l; rw [CantorDyadicGroup.mem_dyadicEnumCoset_iff]; intro j hj
        have hgen0 : dyadicGenVec k σ l j = 0 := by
          rw [dyadicGenVec_apply]; split_ifs <;> simp [dyadicGen_apply, show j ≠ k by omega]
        rw [show g₁ l j = g₀ l j by
          simp only [g₁, Pi.add_apply, CantorDyadicGroup.add_apply, hgen0, add_zero]]
        exact CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp ((mem_dyadicCube.mp hg₀_cube) l) j hj
      refine ⟨g₁, hg₁_cube, ?_⟩
      rw [mem_dyadicSetCoset, mem_dirichletSet]; intro hmem; have h1 := hmem i
      rw [show g₁ + x = (g₀ + x) + dyadicGenVec k σ by dsimp only [g₁]; abel, walshVec_add,
        hg₀_coset i, one_mul, walshVec_dyadicGenVec, Finset.prod_eq_single l₀] at h1
      · have hv1 : (1 : ZMod 2).val = 1 := rfl
        simp [σ, hbit, hv1] at h1; norm_num at h1
      · intro l _ hl; simp [σ, hl]
      · intro h; exact absurd (Finset.mem_univ l₀) h
  obtain ⟨y, hy⟩ := hU_ne; obtain ⟨r, hr⟩ := exists_dyadicCubeAround_subset_of_isOpen hU_open hy
  rw [dyadicCubeAround_eq_dyadicCube] at hr
  have hpos : (0 : ℝ≥0∞) < dyadicVecHaar d (dyadicCube r (fun l ↦ dyadicCosetIdx r (y l))) := by
    rw [dyadicVecHaar_dyadicCube]; exact ENNReal.pow_pos (by simp) _
  exact lt_of_lt_of_le hpos (measure_mono hr)

/-- Localized Theorem 4 (`th-3-5`) on a dyadic cube `dyadicCube k₀ m₀` and coset shift `x`:
if `0 < d`, `0 < N i`, `N` satisfies property P (`hN_P`) with bounded binary Hamming weight
(`hN_pop`), `τ.onCube k₀ m₀ ≠ 0`, `supp τ ∩ Δ₀ ⊆ WD^d(N 1) ⊕ x`, and `c` converges over cubes to
`0` on `Δ₀ \ (WD^d(N 1) ⊕ x)`, then `False`. -/
theorem th_3_5_local {d : ℕ} (hd : 0 < d) {N : ℕ → ℕ}
    (hN_pos : ∀ i, 0 < N i)
    (hN_P : ∀ q : ℕ, ∀ᶠ i in atTop, 2 ^ q ∣ N i)
    (hN_pop : ∃ L : ℕ, ∀ i, (N i).popcount ≤ L)
    (x : DyadicVec d) (c : WalshSeries d) (k₀ : ℕ) (m₀ : Fin d → Fin (2 ^ k₀))
    (hne : (generatedQuasimeasure c).onCube k₀ m₀ ≠ 0)
    (hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (dirichletSet (fun i _ ↦ N i)) x)
    (hconv : ∀ g ∈ dyadicCube k₀ m₀ \ dyadicSetCoset (dirichletSet (fun i _ ↦ N i)) x,
      ConvergesOverCubesTo c g 0) :
    False := by
  classical
  let u : ℂ := ((generatedQuasimeasure c).onCube k₀ m₀)⁻¹
  let c' : WalshSeries d := u • c; let τ' : Quasimeasure d := generatedQuasimeasure c'
  have hτ'_eq : τ' = u • generatedQuasimeasure c := generatedQuasimeasure_smul u c
  have hτ'_cube : τ'.onCube k₀ m₀ = 1 := by
    rw [hτ'_eq, Quasimeasure.onCube_smul, inv_mul_cancel₀ hne]
  have hsupp' : quasimeasureSupp τ' ⊆ quasimeasureSupp (generatedQuasimeasure c) :=
    hτ'_eq ▸ quasimeasureSupp_smul_subset u _
  have hN_tend : Tendsto N atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨I, hI⟩ := eventually_atTop.mp (hN_P M)
    exact ⟨I, fun i hi ↦ (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.le_of_dvd (hN_pos i) (hI i hi))⟩
  let A : Set (DyadicVec d) := (dyadicSetCoset (dirichletSet (fun i _ ↦ N i)) x)ᶜ
  have hconvA : ∀ g ∈ dyadicCube k₀ m₀ ∩ A, ∃ L : ℂ,
      Tendsto (fun i ↦ cubicPartialSum c' (N i) g) atTop (𝓝 L) ∧
      Tendsto (fun i ↦ cubicPartialSum c' (N i + 2 ^ k₀) g) atTop (𝓝 L) := fun g hg ↦
    let hg' := convergesOverCubesTo_iff.mp (convergesOverCubesTo_smul u (hconv g hg))
    ⟨0, hg'.comp hN_tend,
      hg'.comp (tendsto_atTop_mono (fun i ↦ Nat.le_add_right (N i) (2 ^ k₀)) hN_tend)⟩
  have h22 := th_2_2_local hd hN_pos hN_P hN_pop A
    (dyadicSetCoset_measurableSet (dirichletSet_isClosed _) x).compl c' k₀ m₀ hconvA
    (dirichletSet_sdiff_pos hd hN_pos hN_P x k₀ m₀)
  have hnorm_one : ∀ i : ℕ,
      ‖quasimeasureStepIntegral (generatedQuasimeasure c') (max k₀ (Nat.log 2 (N i) + 1))
        ((dyadicCube k₀ m₀).indicator (walshVec (fun _ ↦ N i)))‖ = 1 := fun i ↦ by
    let Ki := max k₀ (Nat.log 2 (N i) + 1); let wi : ℂ := walshVec (fun _ ↦ N i) x
    have hNi_lt : ∀ _ : Fin d, N i < 2 ^ Ki := fun _ ↦ lt_of_lt_of_le
      (Nat.lt_pow_succ_log_self (by decide) (N i))
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hlem4 : wi * quasimeasureStepIntegral τ' Ki
        ((dyadicCube k₀ m₀).indicator (walshVec (fun _ ↦ N i))) = τ'.onCube k₀ m₀ := by
      rw [← quasimeasureStepIntegral_smul, Quasimeasure.onCube_def]
      have hind : (fun g ↦ wi * (dyadicCube k₀ m₀).indicator (walshVec (fun _ ↦ N i)) g) =
          (dyadicBox (fun _ ↦ k₀) m₀).indicator (fun g ↦ wi * walshVec (fun _ ↦ N i) g) := by
        ext g; rw [dyadicCube_def]; simp only [Set.indicator_apply]; split_ifs <;> simp
      rw [hind]
      refine lem_4_of_const τ' (fun _ ↦ le_max_left _ _) m₀
        (fun g ↦ wi * walshVec (fun _ ↦ N i) g)
        (fun m' _ hg ↦ by rw [walshVec_const_on_dyadicCube hNi_lt m' hg]) (fun g hg ↦ ?_)
      rw [← dyadicCube_def] at hg
      have hg_coset := hsupp ⟨hsupp' hg.1, hg.2⟩
      rw [mem_dyadicSetCoset, mem_dirichletSet] at hg_coset
      have hg_i := hg_coset i; rw [walshVec_add, mul_comm] at hg_i; exact hg_i
    have hnorm := congrArg norm hlem4
    rwa [norm_mul, norm_walshVec, one_mul, hτ'_cube, norm_one] at hnorm
  have htend := tendsto_zero_iff_norm_tendsto_zero.mp h22
  simp_rw [hnorm_one] at htend; exact one_ne_zero (tendsto_const_nhds_iff.mp htend)

/-- Theorem 4 (`th-3-5`): if `0 < d`, `∀ i, 0 < N i`, `N` satisfies property P (`hN_P`), and the
binary Hamming weight `(N i).popcount` is uniformly bounded (`hN_pop`), then `WD^d(N 1)` is a
uniqueness set for convergence over cubes. -/
theorem th_3_5 {d : ℕ} (hd : 0 < d) {N : ℕ → ℕ}
    (hN_pos : ∀ i, 0 < N i)
    (hN_P : ∀ q : ℕ, ∀ᶠ i in atTop, 2 ^ q ∣ N i)
    (hN_pop : ∃ L : ℕ, ∀ i, (N i).popcount ≤ L) :
    IsCubeUniquenessSet (dirichletSet (fun i (_ : Fin d) ↦ N i)) := by
  rw [isCubeUniquenessSet_iff]; intro c hc n; by_contra hcn
  have hτ : generatedQuasimeasure c ≠ 0 := fun h0 ↦
    hcn (by have hc0 : c = 0 := generatedQuasimeasure_injective (by simpa using h0); simp [hc0])
  obtain ⟨k₀, m₀, hne⟩ := exists_dyadicCube_onCube_ne_zero hτ
  have hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (dirichletSet (fun i _ ↦ N i)) 0 := fun g hg ↦ by
    rw [mem_dyadicSetCoset, add_zero]
    exact quasimeasureSupp_subset_of_isClosed (dirichletSet_isClosed _) hc hg.1
  exact th_3_5_local hd hN_pos hN_P hN_pop 0 c k₀ m₀ hne hsupp fun g hg ↦
    hc g (by simpa [mem_dyadicSetCoset] using hg.2)

/-! ### Diagonal dyadic planes `D_m` and Theorem 5 (`th-3-2`) -/

private def splitHeadTwo {d m : ℕ} (hm : m + 2 ≤ d) :
    Fin (d - m) ⊕ Fin m ≃ Fin (d - (d - 2)) ⊕ Fin (d - 2) where
  toFun := Sum.elim
    (fun i ↦ if h : i.val < d - (d - 2) then .inl ⟨i.val, h⟩ else .inr ⟨i.val - 2, by omega⟩)
    (fun j ↦ .inr ⟨d - m - 2 + j.val, by omega⟩)
  invFun := Sum.elim (fun i ↦ .inl ⟨i.val, by omega⟩)
    (fun k ↦ if h : k.val < d - m - 2 then .inl ⟨k.val + 2, by omega⟩
      else .inr ⟨k.val - (d - m - 2), by omega⟩)
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> dsimp only [Sum.elim]
    · by_cases h1 : i < d - (d - 2)
      · simp only [h1, ↓reduceDIte]
      · have h2 : i - 2 < d - m - 2 := by omega
        simp only [h1, h2, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have h1 : ¬ (d - m - 2 + j < d - m - 2) := by omega
      simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro (⟨i, hi⟩ | ⟨k, hk⟩) <;> dsimp only [Sum.elim]
    · simp only [hi, ↓reduceDIte]
    · by_cases h1 : k < d - m - 2
      · have h2 : ¬ (k + 2 < d - (d - 2)) := by omega
        simp only [h1, h2, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private def swapTwoEquiv {d m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    Fin d ≃ Fin (d - (d - 2)) ⊕ Fin (d - 2) := e.trans (splitHeadTwo hm)

private theorem dyadicPlaneD_subset_partialDirichlet {d m : ℕ} (hm : m + 2 ≤ d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    dyadicPlaneD e ⊆ partialDirichletTwoPowSet (swapTwoEquiv hm e) id := by
  intro g hg; rw [mem_dyadicPlaneD] at hg; rw [mem_partialDirichletTwoPowSet]; intro i
  let p : Fin (d - (d - 2)) ≃ Fin 2 := (Fin.castOrderIso (by omega : d - (d - 2) = 2)).toEquiv
  rw [walshVec_def, Fintype.prod_equiv p
    (fun l ↦ (CantorDyadicGroup.walsh (2 ^ id i) (g ((swapTwoEquiv hm e).symm (.inl l))) : ℂ))
    (fun b : Fin 2 ↦ (CantorDyadicGroup.walsh (2 ^ id i)
      (g (e.symm (.inl ⟨b.val, by omega⟩))) : ℂ))
    (fun a ↦ by simp [p]; rfl), Fin.prod_univ_two]
  have heq := hg ⟨0, by omega⟩ ⟨1, by omega⟩
  change (CantorDyadicGroup.walsh (2 ^ id i) (g (e.symm (.inl ⟨0, by omega⟩))) : ℂ) *
      (CantorDyadicGroup.walsh (2 ^ id i) (g (e.symm (.inl ⟨1, by omega⟩))) : ℂ) = 1
  rw [← heq]; exact_mod_cast CantorDyadicGroup.walsh_mul_self (2 ^ id i) _

/-- Localized Theorem 5 (`th-3-2`) on a dyadic cube `dyadicCube k₀ m₀` and coset shift `x`:
if `m + 2 ≤ d`, `τ.onCube k₀ m₀ ≠ 0`, `supp τ ∩ Δ₀ ⊆ D_m ⊕ x`, and `c` converges over cubes to
`0` on `Δ₀ \ (D_m ⊕ x)`, then `False`. -/
theorem th_3_2_local {d m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (x : DyadicVec d) (c : WalshSeries d) (k₀ : ℕ) (m₀ : Fin d → Fin (2 ^ k₀))
    (hne : (generatedQuasimeasure c).onCube k₀ m₀ ≠ 0)
    (hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (dyadicPlaneD e) x)
    (hconv : ∀ g ∈ dyadicCube k₀ m₀ \ dyadicSetCoset (dyadicPlaneD e) x,
      ConvergesOverCubesTo c g 0) :
    False := by
  have hsub : dyadicSetCoset (dyadicPlaneD e) x ⊆
      dyadicSetCoset (partialDirichletTwoPowSet (swapTwoEquiv hm e) id) x := by
    intro g hg; rw [mem_dyadicSetCoset] at hg ⊢; exact dyadicPlaneD_subset_partialDirichlet hm e hg
  exact th_3_1_local (m := d - 2) (by omega) (swapTwoEquiv hm e) (fun M ↦ ⟨M, le_rfl⟩)
    x c k₀ m₀ hne (hsupp.trans hsub) (fun g hg ↦ hconv g ⟨hg.1, fun h ↦ hg.2 (hsub h)⟩)

/-- Theorem 5 (`th-3-2`): for `m + 2 ≤ d`, the diagonal dyadic plane `D_m` (`dyadicPlaneD e`) is
a uniqueness set for convergence over cubes. -/
theorem th_3_2 {d m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    IsCubeUniquenessSet (dyadicPlaneD e) :=
  IsCubeUniquenessSet.subset (dyadicPlaneD_subset_partialDirichlet hm e)
    (th_3_1 (m := d - 2) (by omega) (swapTwoEquiv hm e) (fun M ↦ ⟨M, le_rfl⟩))

end Papers.arxiv_2603_00747
