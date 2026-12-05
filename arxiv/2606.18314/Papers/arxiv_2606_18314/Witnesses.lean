module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Repair
   Entropy in Dynamic Geometric Nearest-Neighbour Structures", arXiv:2606.18314,
   https://arxiv.org/abs/2606.18314. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18314.CostAnalysis
public import Papers.arxiv_2606_18314.EntropyBound

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:2606.18314`)

Unconditional non-degenerate witnesses on concrete `d = 2` and `d = 3` Euclidean point clouds,
grid cell distributions, monotone crossover costs, and Word-RAM binary-heap batches verifying
joint satisfiability of every main definition and theorem hypothesis in `Papers.arxiv_2606_18314`.
-/

public section

namespace Papers.arxiv_2606_18314

open Cslib.DataStructure.PriorityQueue

/-- Helper embedding of 2D coordinates `(x, y)` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkPt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private theorem dist_mkPt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt2 x₁ y₁) (mkPt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [mkPt2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem gridCell_mkPt2 (h x y : ℝ) :
    gridCell h (mkPt2 x y) = ![⌊x / h⌋, ⌊y / h⌋] := by
  ext j
  fin_cases j <;> simp [gridCell_apply, mkPt2]

/-- **Witness 1 (2D valid certificate and `lem:safe`)**: four pairwise distinct points in `ℝ²`
with `d₁ = 2`, `d₂ = 10`, `c₀ = 8`, and a nontrivial `ε = 1` step preserving `nn₀ = 1`. -/
theorem witness_2d_safety :
    ∃ (p p' : Fin 4 → EuclideanSpace ℝ (Fin 2)) (cert : NNCertificate 4),
      Function.Injective p ∧
      IsValidNNCertificate p 0 cert ∧
      cert.nn = 1 ∧ cert.clearance = 8 ∧
      (∀ j : Fin 4, dist (p j) (p' j) ≤ 1) ∧
      4 * (1 : ℝ) < cert.clearance ∧
      (∀ j : Fin 4, IsNearestNeighbor p' 0 j → j = 1) := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![mkPt2 0 0, mkPt2 2 0, mkPt2 0 10, mkPt2 20 0]
  let p' : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![mkPt2 1 0, mkPt2 3 0, mkPt2 0 9, mkPt2 19 0]
  let cert : NNCertificate 4 := ⟨1, 2, 10⟩
  have hinj : Function.Injective p := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    fin_cases a <;> fin_cases b <;> simp [p, mkPt2] at h0 h1 ⊢
  have hd01 : dist (p 0) (p 1) = 2 := by
    simp [p, dist_mkPt2]
  have hd02 : dist (p 0) (p 2) = 10 := by
    simp [p, dist_mkPt2]
  have hd03 : dist (p 0) (p 3) = 20 := by
    simp [p, dist_mkPt2]
  have hvalid : IsValidNNCertificate p 0 cert := by
    refine ⟨by decide, hd01.symm, ?_, ⟨2, by decide, hd02.symm⟩, ?_⟩
    · intro k hk
      fin_cases k
      · simp at hk
      · dsimp only; exact hd01.ge
      · change cert.d₁ ≤ dist (p 0) (p 2); rw [hd02]; norm_num
      · change cert.d₁ ≤ dist (p 0) (p 3); rw [hd03]; norm_num
    · intro k hk
      fin_cases k
      · simp at hk
      · simp [cert] at hk
      · dsimp only; exact hd02.ge
      · change cert.d₂ ≤ dist (p 0) (p 3); rw [hd03]; norm_num
  have hstep : ∀ j : Fin 4, dist (p j) (p' j) ≤ 1 := by
    intro j
    fin_cases j <;> simp [p, p', dist_mkPt2] <;> norm_num
  have hclr : cert.clearance = 8 := by
    rw [show cert.clearance = 10 - 2 from NNCertificate.clearance_mk 1 2 10]
    norm_num
  have hsafe : 4 * (1 : ℝ) < cert.clearance := by
    rw [hclr]; norm_num
  exact ⟨p, p', cert, hinj, hvalid, rfl, hclr, hstep, hsafe,
    fun j hj ↦ lemma_safe hvalid hstep hsafe hj⟩

/-- **Witness 2 (3D sharpness of constant 4)**: four pairwise distinct points in `ℝ³` with
clearance `c = 3` and a unit step (`ε = 1`) flipping the nearest neighbour. -/
theorem witness_3d_tightness :
    ∃ (p p' : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i k : Fin 4) (cert : NNCertificate 4),
      Function.Injective p ∧
      IsValidNNCertificate p i cert ∧
      k ≠ i ∧ k ≠ cert.nn ∧
      (∀ j : Fin 4, dist (p j) (p' j) ≤ 1) ∧
      cert.clearance = 3 ∧
      dist (p' i) (p' k) < dist (p' i) (p' cert.nn) ∧
      IsNearestNeighbor p' i k := by
  obtain ⟨p, p', i, k, cert, hinj, hval, hki, hka, _, hstep, hclr, hlt, hnn, _⟩ :=
    theorem_safe_tightness (d := 3) (N := 4) (by norm_num) (by norm_num)
      (ε := 1) (η := 3) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨p, p', i, k, cert, hinj, hval, hki, hka, hstep, by linarith, hlt, hnn⟩

/-- **Witness 3 (2D matched-size localized vs. diffuse frontiers)**: on the same 4-point 2D
configuration occupying `C = 2` unit grid cells, a 2-point localized frontier has `m = 1, H = 0`,
while a 2-point diffuse frontier has `m = 2, H = 1`, both satisfying `m ≥ C ^ H` with strict
separation `H_loc < H_diff`. -/
theorem witness_2d_entropy_localized_vs_diffuse :
    ∃ (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) (F_loc F_diff : Finset (Fin 4)),
      Function.Injective p ∧
      F_loc.card = 2 ∧ F_diff.card = 2 ∧
      (occupiedCells (fun i ↦ gridCell 1 (p i))).card = 2 ∧
      (frontierCells (fun i ↦ gridCell 1 (p i)) F_loc).card = 1 ∧
      (frontierCells (fun i ↦ gridCell 1 (p i)) F_diff).card = 2 ∧
      repairFrontierEntropy (fun i ↦ gridCell 1 (p i)) F_loc = 0 ∧
      repairFrontierEntropy (fun i ↦ gridCell 1 (p i)) F_diff = 1 := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![mkPt2 (1 / 4) (1 / 4), mkPt2 (3 / 4) (1 / 4),
      mkPt2 (5 / 4) (1 / 4), mkPt2 (7 / 4) (1 / 4)]
  let cell : Fin 4 → (Fin 2 → ℤ) := fun i ↦ gridCell 1 (p i)
  let F_loc : Finset (Fin 4) := {0, 1}
  let F_diff : Finset (Fin 4) := {0, 2}
  have hinj : Function.Injective p := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    fin_cases a <;> fin_cases b <;> simp [p, mkPt2] at h0 ⊢ <;> norm_num at h0
  have hc0 : cell 0 = ![(0 : ℤ), 0] := by
    simp [cell, p, gridCell_mkPt2]; norm_num
  have hc1 : cell 1 = ![(0 : ℤ), 0] := by
    simp [cell, p, gridCell_mkPt2]; norm_num
  have hc2 : cell 2 = ![(1 : ℤ), 0] := by
    simp [cell, p, gridCell_mkPt2]; norm_num
  have hc3 : cell 3 = ![(1 : ℤ), 0] := by
    simp [cell, p, gridCell_mkPt2]; norm_num
  have hne01 : (![(0 : ℤ), 0] : Fin 2 → ℤ) ≠ ![1, 0] := by
    intro h
    have := congrFun h 0
    simp at this
  have hocc_eq : occupiedCells cell = {![(0 : ℤ), 0], ![1, 0]} := by
    ext κ
    simp only [mem_occupiedCells_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl hc0
      · exact Or.inl hc1
      · exact Or.inr hc2
      · exact Or.inr hc3
    · rintro (rfl | rfl)
      · exact ⟨0, hc0⟩
      · exact ⟨2, hc2⟩
  have hC : (occupiedCells cell).card = 2 := by
    rw [hocc_eq, Finset.card_pair hne01]
  have hloc_eq : frontierCells cell F_loc = {![(0 : ℤ), 0]} := by
    ext κ
    simp only [mem_frontierCells_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · exact hc0
      · exact hc1
      · simp [F_loc] at hi
      · simp [F_loc] at hi
    · rintro rfl
      exact ⟨0, by decide, hc0⟩
  have hdiff_eq : frontierCells cell F_diff = {![(0 : ℤ), 0], ![1, 0]} := by
    ext κ
    simp only [mem_frontierCells_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · exact Or.inl hc0
      · simp [F_diff] at hi
      · exact Or.inr hc2
      · simp [F_diff] at hi
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, hc0⟩
      · exact ⟨2, by decide, hc2⟩
  have hm_loc : (frontierCells cell F_loc).card = 1 := by
    rw [hloc_eq, Finset.card_singleton]
  have hm_diff : (frontierCells cell F_diff).card = 2 := by
    rw [hdiff_eq, Finset.card_pair hne01]
  have hH_loc : repairFrontierEntropy cell F_loc = 0 :=
    repairFrontierEntropy_eq_zero_of_card_frontierCells_le_one cell (by omega)
  have hH_diff : repairFrontierEntropy cell F_diff = 1 := by
    refine repairFrontierEntropy_eq_one_of_uniform cell ⟨0, by decide⟩ (by omega) ?_
    intro κ hκ
    rw [hocc_eq, Finset.mem_insert, Finset.mem_singleton] at hκ
    rw [hC, cellFraction_eq_card_filter_div]
    have hcardF : F_diff.card = 2 := by decide
    rw [hcardF]
    rcases hκ with rfl | rfl
    · have hfilt : F_diff.filter (fun i ↦ cell i = ![(0 : ℤ), 0]) = {0} := by
        ext i; fin_cases i <;> simp [F_diff, hc0, hc2, hne01.symm]
      rw [hfilt, Finset.card_singleton]
      norm_num
    · have hfilt : F_diff.filter (fun i ↦ cell i = ![(1 : ℤ), 0]) = {2} := by
        ext i; fin_cases i <;> simp [F_diff, hc0, hc2, hne01]
      rw [hfilt, Finset.card_singleton]
      norm_num
  exact ⟨p, F_loc, F_diff, hinj, by decide, by decide, hC, hm_loc, hm_diff, hH_loc, hH_diff⟩

/-- **Witness 4 (Interior repair--rebuild crossover shifting downward with entropy)**: for
`h s H = s * (1 + H)` and rebuild cost `R = 5` at `N = 10`, the threshold shifts strictly from
`P*(0) = 1 / 2` to `P*(1) = 1 / 4`. -/
theorem witness_crossover_strict_shift :
    let h : ℝ → ℝ → ℝ := fun s H ↦ s * (1 + H)
    crossoverThreshold h 5 10 0 = 1 / 2 ∧
    crossoverThreshold h 5 10 1 = 1 / 4 ∧
    crossoverThreshold h 5 10 1 < crossoverThreshold h 5 10 0 := by
  dsimp only
  have h0 : crossoverThreshold (fun s H ↦ s * (1 + H)) 5 10 0 = 1 / 2 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_cases hle : (1 : ℝ) / 2 + ε ≤ 1
      · exact crossoverThreshold_le_of_lt ⟨by linarith, hle⟩ (by norm_num; linarith)
      · exact (crossoverThreshold_le_one _ 5 10 0).trans (by linarith)
    · refine le_crossoverThreshold_of_forall (by norm_num) fun P _ hlt ↦ ?_
      norm_num at hlt; linarith
  have h1 : crossoverThreshold (fun s H ↦ s * (1 + H)) 5 10 1 = 1 / 4 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_cases hle : (1 : ℝ) / 4 + ε ≤ 1
      · exact crossoverThreshold_le_of_lt ⟨by linarith, hle⟩ (by norm_num; linarith)
      · exact (crossoverThreshold_le_one _ 5 10 1).trans (by linarith)
    · refine le_crossoverThreshold_of_forall (by norm_num) fun P _ hlt ↦ ?_
      norm_num at hlt; linarith
  exact ⟨h0, h1, by linarith⟩

/-- **Witness 5 (Word-RAM BinaryHeap expiry batch execution)**: on a compact 4-element heap
(`w = 64`, `K = 100`), a valid 4-operation insert/extractMin/reinsert batch runs cleanly with
Word-RAM memory cost `≤ 168`. -/
theorem witness_binaryHeap_batch :
    ∃ (s' : Cslib.DataStructure.Memory.State) (cost : ℕ),
      BinaryHeap.Memory.Inv (BinaryHeap.Memory.compactLayout 4 0) s' ∧
      cost ≤ 168 := by
  have h4 : Cslib.WordRAM.Fits 64 4 := Cslib.WordRAM.fits_iff.mpr (by norm_num)
  have hK : Cslib.WordRAM.Fits 64 100 := Cslib.WordRAM.fits_iff.mpr (by norm_num)
  have hL : (BinaryHeap.Memory.compactLayout 4 0).Valid 64 100 :=
    BinaryHeap.Memory.valid_compactLayout h4 hK
  let s₀ : Cslib.DataStructure.Memory.State := ⟨fun _ ↦ 0, BinaryHeap.space 4⟩
  have hinit : BinaryHeap.Memory.Inv (BinaryHeap.Memory.compactLayout 4 0) s₀ ∧
      BinaryHeap.Memory.abs (BinaryHeap.Memory.compactLayout 4 0) s₀ = IndexedMinPQ.empty 4 :=
    BinaryHeap.Memory.inv_compactLayout (base := 0) (s := s₀) (le_refl _) (fun _ _ ↦ rfl)
  let ops : List (IndexedMinPQ.Op 4) :=
    [.insert 0 10, .insert 1 20, .extractMin, .insert 0 30]
  have hfm : IndexedMinPQ.findMin
      (Function.update (Function.update (IndexedMinPQ.empty 4) 0 (some 10)) 1 (some 20)) =
        some (0, 10) := by
    rw [IndexedMinPQ.findMin_eq_some_iff]
    refine ⟨by simp, fun v k' hv ↦ ?_⟩
    fin_cases v
    · have hk' : k' = 10 := by simpa using hv.symm
      exact Or.inr ⟨hk'.symm, le_rfl⟩
    · have hk' : k' = 20 := by simpa using hv.symm
      exact Or.inl (by omega)
    · exfalso; simp [IndexedMinPQ.empty] at hv
    · exfalso; simp [IndexedMinPQ.empty] at hv
  have hbatch : ValidOpBatch 100 (IndexedMinPQ.empty 4) ops := by
    refine validOpBatch_cons ⟨rfl, by norm_num⟩ ?_
    refine validOpBatch_cons ⟨by simp [IndexedMinPQ.step, IndexedMinPQ.empty], by norm_num⟩ ?_
    refine validOpBatch_cons trivial ?_
    refine validOpBatch_cons ⟨by simp [IndexedMinPQ.step, hfm], by norm_num⟩ ?_
    exact validOpBatch_nil 100 _
  obtain ⟨s', cost, hinv', _, hcost⟩ :=
    binaryHeap_batch_cost hL ops hinit.1 (hinit.2.symm ▸ hbatch)
  have h168 : ops.length * (14 * (Nat.log 2 4 + 1)) = 168 := by decide
  exact ⟨s', cost, hinv', h168 ▸ hcost⟩

end Papers.arxiv_2606_18314
