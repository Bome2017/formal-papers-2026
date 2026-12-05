module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Anna Johnsen-Yu, "Embedding
   Equitable Rectangles", arXiv:2606.26335, https://arxiv.org/abs/2606.26335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26335.MultiArrays
public import Papers.arxiv_2606_26335.Necessity
public import Papers.arxiv_2606_26335.Claim2

import PaperLib.Combinatorics.GraphFactor.BipartiteFactor
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.Linarith

/-!
# Initial Multi-Array Completion via Ore's Theorem (Lemma 2.1)

Formalizes Section 2.3 initial multi-array construction and Lemma 2.1
(`arXiv_Embedding_Equitable_Rectangles.tex:368-484`) for Bahmanian and Johnsen-Yu,
*Embedding Equitable Rectangles* (`arXiv:2606.26335`):

1. Extraction of bipartite `f`-factors on the unsaturated-row/column multigraph via Ore's theorem
   (`Graph.IsBipartition.hasFFactor_iff_ore` on `Graph.ofBiadjMatrix`).
2. Automatic row/column lower-bound recovery when `s = n` or `r = n` directly from equation (2)
   and upper bounds (`floor_le_rowCount_of_s_eq_n`, `floor_le_colCount_of_r_eq_n`).
3. Construction of the initial `(r + min 1 (n - r)) × (s + min 1 (n - s))` multi-array completion
   (`claim1_validMultiCompletion_of_upper`, `claim1_validMultiCompletion`, and `claim1`).
4. Full sufficiency of Theorem 1.3 (`main2_sufficiency_of_upper`, `main2_sufficiency`) via
   Lemma 2.2.

## Source correspondence

Corresponds to Section 2.3 Lemma 2.1 (`arXiv_Embedding_Equitable_Rectangles.tex:368-484`) and
Theorem 1.3 sufficiency (`arXiv_Embedding_Equitable_Rectangles.tex:208-220, 485`) of
`arXiv:2606.26335`. Both `claim1_validMultiCompletion` and `claim1` state and prove the normalized
bounds with `r < n` / `s < n` boundary guards; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

/-! ### 1. Ore's Bipartite `f`-Factor Extraction -/

section OreFactorExtraction

open scoped Graph

private def leftV {X Y : Type*} (A : Matrix X Y ℕ) (x : X) :
    V(Graph.ofBiadjMatrix A) :=
  ⟨.inl x, (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩

private def rightV {X Y : Type*} (A : Matrix X Y ℕ) (y : Y) :
    V(Graph.ofBiadjMatrix A) :=
  ⟨.inr y, (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩

private theorem sum_leftFinset {X Y M₀ : Type*} [Fintype X] [AddCommMonoid M₀]
    (A : Matrix X Y ℕ) (w : V(Graph.ofBiadjMatrix A) → M₀) :
    ∑ v ∈ Graph.ofBiadjMatrixLeftFinset A, w v = ∑ x : X, w (leftV A x) :=
  (Finset.sum_bij (fun (x : X) _ ↦ leftV A x)
    (fun x _ ↦ (Graph.mem_ofBiadjMatrixLeftFinset_iff A _).mpr ⟨x, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h))
    (fun v hv ↦ let ⟨x, hx⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff A v).mp hv
      ⟨x, Finset.mem_univ x, Subtype.ext hx.symm⟩) (fun _ _ ↦ rfl)).symm

private theorem sum_rightFinset {X Y M₀ : Type*} [Fintype Y] [AddCommMonoid M₀]
    (A : Matrix X Y ℕ) (w : V(Graph.ofBiadjMatrix A) → M₀) :
    ∑ v ∈ Graph.ofBiadjMatrixRightFinset A, w v = ∑ y : Y, w (rightV A y) :=
  (Finset.sum_bij (fun (y : Y) _ ↦ rightV A y)
    (fun y _ ↦ (Graph.mem_ofBiadjMatrixRightFinset_iff A _).mpr ⟨y, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h))
    (fun v hv ↦ let ⟨y, hy⟩ := (Graph.mem_ofBiadjMatrixRightFinset_iff A v).mp hv
      ⟨y, Finset.mem_univ y, Subtype.ext hy.symm⟩) (fun _ _ ↦ rfl)).symm

private theorem sum_coe_leftFinset {X Y M₀ : Type*} [Fintype X] [AddCommMonoid M₀]
    (A : Matrix X Y ℕ) (w : Graph.ofBiadjMatrixLeftFinset A → M₀) :
    ∑ x : Graph.ofBiadjMatrixLeftFinset A, w x =
      ∑ i : X, w ⟨leftV A i, (Graph.mem_ofBiadjMatrixLeftFinset_iff A _).mpr ⟨i, rfl⟩⟩ :=
  (Finset.sum_bij
    (fun (i : X) _ ↦ (⟨leftV A i, (Graph.mem_ofBiadjMatrixLeftFinset_iff A _).mpr ⟨i, rfl⟩⟩ :
      Graph.ofBiadjMatrixLeftFinset A))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Sum.inl_injective (congrArg (fun z ↦ z.1.1) h))
    (fun x _ ↦ let ⟨i, hi⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff A x.1).mp x.2
      ⟨i, Finset.mem_univ i, Subtype.ext (Subtype.ext hi.symm)⟩) (fun _ _ ↦ rfl)).symm

private theorem sum_coe_rightFinset {X Y M₀ : Type*} [Fintype Y] [AddCommMonoid M₀]
    (A : Matrix X Y ℕ) (w : Graph.ofBiadjMatrixRightFinset A → M₀) :
    ∑ y : Graph.ofBiadjMatrixRightFinset A, w y =
      ∑ j : Y, w ⟨rightV A j, (Graph.mem_ofBiadjMatrixRightFinset_iff A _).mpr ⟨j, rfl⟩⟩ :=
  (Finset.sum_bij
    (fun (j : Y) _ ↦ (⟨rightV A j, (Graph.mem_ofBiadjMatrixRightFinset_iff A _).mpr ⟨j, rfl⟩⟩ :
      Graph.ofBiadjMatrixRightFinset A))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Sum.inr_injective (congrArg (fun z ↦ z.1.1) h))
    (fun y _ ↦ let ⟨j, hj⟩ := (Graph.mem_ofBiadjMatrixRightFinset_iff A y.1).mp y.2
      ⟨j, Finset.mem_univ j, Subtype.ext (Subtype.ext hj.symm)⟩) (fun _ _ ↦ rfl)).symm

/-- Given `IsEquitableProfile n k ρ`, nonnegativity and sum of `fSeq r n ρ a`, and equation (2)
on `etaRow`, Ore's bipartite `f`-factor theorem on `Graph.ofBiadjMatrix` yields a row-symbol
incidence matrix `Θ : Fin r → Fin k → ℕ` bounded by `etaRow n ρ M {i} ℓ` with the prescribed row
and symbol sums. -/
private theorem exists_row_edge_matrix_of_ncond2 {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hp : IsEquitableProfile n k ρ) (M : Fin r → Fin s → Fin k) (a : Fin k → ℕ)
    (hf0 : ∀ ℓ : Fin k, 0 ≤ fSeq r n ρ a ℓ)
    (hsum_a : ∑ ℓ : Fin k, (a ℓ : ℤ) =
      ((n : ℤ) - r) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋))
    (hncond : ∀ I : Finset (Fin r),
      (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ≤
        ∑ ℓ : Fin k, min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) :
    ∃ Θ : Fin r → Fin k → ℕ,
      (∀ i ℓ, Θ i ℓ ≤ etaRow n ρ M {i} ℓ) ∧
      (∀ i, ∑ ℓ : Fin k, (Θ i ℓ : ℤ) = ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ∧
      (∀ ℓ, ∑ i : Fin r, (Θ i ℓ : ℤ) = fSeq r n ρ a ℓ) := by
  classical
  let A : Matrix (Fin r) (Fin k) ℕ := Matrix.of fun i ℓ ↦ etaRow n ρ M {i} ℓ
  let G := Graph.ofBiadjMatrix A
  let X := Graph.ofBiadjMatrixLeftFinset A
  let Y := Graph.ofBiadjMatrixRightFinset A
  have hXY := Graph.isBipartition_ofBiadjMatrix A
  have : Finite E(G) := (Graph.finite_edgeSet_ofBiadjMatrix A).to_subtype
  let rowDef : ℤ := ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n
  have hrowDef_nn : 0 ≤ rowDef := sum_ceil_sub_nonneg hp
  let f : V(G) → ℕ := fun v ↦
    match v.1 with
    | .inl _ => rowDef.toNat
    | .inr ℓ => (fSeq r n ρ a ℓ).toNat
  have hbalZ : ((∑ x ∈ X, f x : ℕ) : ℤ) = ((∑ y ∈ Y, f y : ℕ) : ℤ) := by
    rw [sum_leftFinset A, sum_rightFinset A]
    have hL : ((∑ i : Fin r, f (leftV A i) : ℕ) : ℤ) = (r : ℤ) * rowDef := by
      have hfn : ∀ i : Fin r, f (leftV A i) = rowDef.toNat := fun _ ↦ rfl
      simp_rw [hfn, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul,
        Int.toNat_of_nonneg hrowDef_nn]
    have hR : ((∑ ℓ : Fin k, f (rightV A ℓ) : ℕ) : ℤ) = ∑ ℓ : Fin k, fSeq r n ρ a ℓ := by
      have hfn : ∀ ℓ : Fin k, (f (rightV A ℓ) : ℤ) = fSeq r n ρ a ℓ := fun ℓ ↦
        Int.toNat_of_nonneg (hf0 ℓ)
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hfn ℓ
    have hsum_rhoZ : ∑ ℓ : Fin k, (ρ ℓ : ℤ) = (n : ℤ) * n := by
      rw [← Nat.cast_sum, hp.sum_rho, sq, Nat.cast_mul]
    rw [hL, hR]
    simp only [fSeq_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_rhoZ, hsum_a]
    dsimp only [rowDef]
    ring
  have hbal : ∑ x ∈ X, f x = ∑ y ∈ Y, f y := Int.ofNat.inj hbalZ
  have hore : ∀ B ⊆ X, ∑ x ∈ B, f x ≤
      ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.1} (Subtype.val '' (B : Set V(G)))) := by
    intro B hBX
    let emb : Fin r ↪ V(G) := ⟨leftV A, fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩
    let I : Finset (Fin r) := Finset.univ.filter fun i ↦ leftV A i ∈ B
    have hB_eq : B = I.map emb := by
      ext b
      rw [Finset.mem_map]
      constructor
      · intro hb
        obtain ⟨i, hi⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff A b).mp (hBX hb)
        have hib : leftV A i = b := Subtype.ext hi.symm
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hib.symm ▸ hb⟩, hib⟩
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
    have hLHS : ((∑ x ∈ B, f x : ℕ) : ℤ) = (I.card : ℤ) * rowDef := by
      rw [hB_eq, Finset.sum_map]
      have hfn : ∀ i : Fin r, f (emb i) = rowDef.toNat := fun _ ↦ rfl
      simp_rw [hfn, Finset.sum_const, smul_eq_mul, Nat.cast_mul, Int.toNat_of_nonneg hrowDef_nn]
    have hRHS :
        ((∑ y ∈ Y,
          min (f y) (G.betweenEdgeCount {y.1} (Subtype.val '' (B : Set V(G)))) : ℕ) : ℤ) =
          ∑ ℓ : Fin k, min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ) := by
      rw [sum_rightFinset A, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hne : ∀ b ∈ B, (rightV A ℓ).1 ≠ b.1 := by
        intro b hb
        obtain ⟨i, hi⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff A b).mp (hBX hb)
        rw [hi]
        exact Sum.inr_ne_inl
      have hcnt : G.betweenEdgeCount {(rightV A ℓ).1} (Subtype.val '' (B : Set V(G))) =
          etaRow n ρ M I ℓ := by
        rw [Graph.betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity hne, hB_eq,
          Finset.sum_map, etaRow_eq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [emb, leftV, rightV]
        exact Graph.edgeMultiplicity_ofBiadjMatrix_inr_inl A ℓ i
      rw [hcnt, Nat.cast_min]
      have hfR : (f (rightV A ℓ) : ℤ) = fSeq r n ρ a ℓ := Int.toNat_of_nonneg (hf0 ℓ)
      rw [hfR]
    exact (Nat.cast_le (α := ℤ)).mp (by rw [hLHS, hRHS]; exact hncond I)
  obtain ⟨F, hF⟩ := Graph.hasFFactor_iff.mp ((hXY.hasFFactor_iff_ore f).mpr ⟨hbal, hore⟩)
  obtain ⟨hFG, hdeg⟩ := Graph.isFFactor_iff_degree.mp hF
  refine ⟨fun i ℓ ↦ F.edgeMultiplicity (.inl i) (.inr ℓ), ?_, ?_, ?_⟩
  · intro i ℓ
    exact (Graph.edgeMultiplicity_mono hFG.le (Graph.finite_edgeSet_ofBiadjMatrix A)
      (.inl i) (.inr ℓ)).trans_eq (by simp [A])
  · intro i
    let vi : Graph.ofBiadjMatrixLeftFinset A :=
      ⟨leftV A i, (Graph.mem_ofBiadjMatrixLeftFinset_iff A _).mpr ⟨i, rfl⟩⟩
    have h1 := hXY.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_left
      (Graph.finite_edgeSet_ofBiadjMatrix A) hFG vi
    rw [hdeg (leftV A i), sum_coe_rightFinset A] at h1
    have h1' : (rowDef.toNat : ℤ) =
        ∑ ℓ : Fin k, (F.edgeMultiplicity (.inl i) (.inr ℓ) : ℤ) := by
      have : rowDef.toNat = ∑ ℓ : Fin k, F.edgeMultiplicity (.inl i) (.inr ℓ) := by
        simpa [f, vi, leftV, rightV] using h1
      rw [← Nat.cast_sum, this]
    rw [← h1', Int.toNat_of_nonneg hrowDef_nn]
  · intro ℓ
    let vℓ : Graph.ofBiadjMatrixRightFinset A :=
      ⟨rightV A ℓ, (Graph.mem_ofBiadjMatrixRightFinset_iff A _).mpr ⟨ℓ, rfl⟩⟩
    have h2 := hXY.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_right
      (Graph.finite_edgeSet_ofBiadjMatrix A) hFG vℓ
    rw [hdeg (rightV A ℓ), sum_coe_leftFinset A] at h2
    have h2' : ((fSeq r n ρ a ℓ).toNat : ℤ) =
        ∑ i : Fin r, (F.edgeMultiplicity (.inl i) (.inr ℓ) : ℤ) := by
      have : (fSeq r n ρ a ℓ).toNat = ∑ i : Fin r, F.edgeMultiplicity (.inl i) (.inr ℓ) := by
        simpa [f, vℓ, leftV, rightV] using h2
      rw [← Nat.cast_sum, this]
    rw [← h2', Int.toNat_of_nonneg (hf0 ℓ)]

end OreFactorExtraction

/-! ### 2. Automatic Row/Column Lower Bounds When `s = n` or `r = n` -/

section FullRowColLowerBounds

private lemma etaRow_singleton_le_ceil_sub_rowCount {r s k n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (i : Fin r) (ℓ : Fin k) :
    (etaRow n ρ M {i} ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉ - (rowCount M i ℓ : ℤ) := by
  by_cases hd : n ∣ ρ ℓ
  · rw [etaRow_of_dvd _ _ _ _ hd, Nat.cast_zero]
    linarith [hrow i ℓ]
  · by_cases hlt : (rowCount M i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉
    · have hle : (etaRow n ρ M {i} ℓ : ℤ) ≤ 1 := by
        exact_mod_cast etaRow_singleton_le_one n ρ M i ℓ
      linarith
    · have heta0 : etaRow n ρ M {i} ℓ = 0 := by
        rw [etaRow_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro i' hi'
        rwa [Finset.mem_singleton.mp hi']
      rw [heta0, Nat.cast_zero]
      linarith [hrow i ℓ]

/-- When `s = n`, upper bounds `(rowCount M i ℓ : ℤ) ≤ ⌈ρ ℓ / n⌉` together with equation (2)
automatically force the lower bounds `⌊ρ ℓ / n⌋ ≤ (rowCount M i ℓ : ℤ)`. -/
private theorem floor_le_rowCount_of_s_eq_n {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hp : IsEquitableProfile n k ρ) (hs_eq : s = n) (M : Fin r → Fin s → Fin k)
    (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) {a : Fin k → ℕ}
    (hncond : ∀ I : Finset (Fin r),
      (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ≤
        ∑ ℓ : Fin k, min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) :
    ∀ (i : Fin r) (ℓ : Fin k), ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ) := by
  intro i ℓ
  have hsing := hncond {i}
  rw [Finset.card_singleton, Nat.cast_one, one_mul] at hsing
  have hsum_rc : ∑ ℓ' : Fin k, (rowCount M i ℓ' : ℤ) = n := by
    rw [← Nat.cast_sum, sum_rowCount_eq M i, hs_eq]
  have hsum_le : ∑ ℓ' : Fin k, (⌈(ρ ℓ' : ℚ) / n⌉ - (rowCount M i ℓ' : ℤ)) ≤
      ∑ ℓ' : Fin k, (etaRow n ρ M {i} ℓ' : ℤ) := by
    calc
      ∑ ℓ' : Fin k, (⌈(ρ ℓ' : ℚ) / n⌉ - (rowCount M i ℓ' : ℤ))
          = ∑ ℓ' : Fin k, ⌈(ρ ℓ' : ℚ) / n⌉ - n := by
            rw [Finset.sum_sub_distrib, hsum_rc]
      _ ≤ ∑ ℓ' : Fin k, min (fSeq r n ρ a ℓ') (etaRow n ρ M {i} ℓ' : ℤ) := hsing
      _ ≤ ∑ ℓ' : Fin k, (etaRow n ρ M {i} ℓ' : ℤ) :=
            Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
  have hpt : ∀ ℓ' : Fin k, (etaRow n ρ M {i} ℓ' : ℤ) ≤
      ⌈(ρ ℓ' : ℚ) / n⌉ - (rowCount M i ℓ' : ℤ) :=
    etaRow_singleton_le_ceil_sub_rowCount hrow i
  have hsum_eq : ∑ ℓ' : Fin k, (etaRow n ρ M {i} ℓ' : ℤ) =
      ∑ ℓ' : Fin k, (⌈(ρ ℓ' : ℚ) / n⌉ - (rowCount M i ℓ' : ℤ)) :=
    le_antisymm (Finset.sum_le_sum fun ℓ' _ ↦ hpt ℓ') hsum_le
  have heq : (etaRow n ρ M {i} ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉ - (rowCount M i ℓ : ℤ) :=
    (Finset.sum_eq_sum_iff_of_le (fun ℓ' _ ↦ hpt ℓ')).mp hsum_eq ℓ (Finset.mem_univ _)
  by_cases hd : n ∣ ρ ℓ
  · have hce := ceil_rat_div_eq_floor_of_dvd hp.n_pos hd
    rw [etaRow_of_dvd _ _ _ _ hd, Nat.cast_zero] at heq
    linarith
  · have hce := ceil_rat_div_eq_floor_add_one_of_not_dvd hp.n_pos hd
    have heta_le : (etaRow n ρ M {i} ℓ : ℤ) ≤ 1 := by
      exact_mod_cast etaRow_singleton_le_one n ρ M i ℓ
    linarith

/-- Column analogue of `floor_le_rowCount_of_s_eq_n`. -/
private theorem floor_le_colCount_of_r_eq_n {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hp : IsEquitableProfile n k ρ) (hr_eq : r = n) (M : Fin r → Fin s → Fin k)
    (hcol : ∀ j ℓ, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) {b : Fin k → ℕ}
    (hncond : ∀ J : Finset (Fin s),
      (J.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ≤
        ∑ ℓ : Fin k, min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) :
    ∀ (j : Fin s) (ℓ : Fin k), ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ) := by
  intro j ℓ
  have hrow : ∀ j' ℓ', (rowCount (arrayTranspose M) j' ℓ' : ℤ) ≤ ⌈(ρ ℓ' : ℚ) / n⌉ := by
    intro j' ℓ'; simpa [rowCount_arrayTranspose] using hcol j' ℓ'
  have hncond' : ∀ J : Finset (Fin s),
      (J.card : ℤ) * (∑ ℓ' : Fin k, ⌈(ρ ℓ' : ℚ) / n⌉ - n) ≤
        ∑ ℓ' : Fin k, min (fSeq s n ρ b ℓ') (etaRow n ρ (arrayTranspose M) J ℓ' : ℤ) := by
    intro J; simpa [etaRow_arrayTranspose] using hncond J
  simpa [rowCount_arrayTranspose] using
    floor_le_rowCount_of_s_eq_n hp hr_eq (arrayTranspose M) hrow hncond' j ℓ

end FullRowColLowerBounds

/-! ### 3. Initial Multi-Array Construction and Invariants -/

section InitialMultiArray

private def multisetOfCounts {k : ℕ} (c : Fin k → ℕ) : Multiset (Fin k) :=
  ∑ ℓ : Fin k, Multiset.replicate (c ℓ) ℓ

private lemma count_sum_multiset {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (a : α) :
    (∑ x ∈ s, f x).count a = ∑ x ∈ s, (f x).count a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [hx, ih]

@[simp]
private lemma count_multisetOfCounts {k : ℕ} (c : Fin k → ℕ) (ℓ : Fin k) :
    (multisetOfCounts c).count ℓ = c ℓ := by
  rw [multisetOfCounts, count_sum_multiset]
  simp [Multiset.count_replicate]

private lemma card_sum_multiset {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ x ∈ s, f x).card = ∑ x ∈ s, (f x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [hx, ih]

@[simp]
private lemma card_multisetOfCounts {k : ℕ} (c : Fin k → ℕ) :
    (multisetOfCounts c).card = ∑ ℓ : Fin k, c ℓ := by
  rw [multisetOfCounts, card_sum_multiset]
  simp [Multiset.card_replicate]

private lemma edge_bound_sub_nonneg {r s k n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    {Θ : Fin r → Fin k → ℕ} (hΘ : ∀ i ℓ, Θ i ℓ ≤ etaRow n ρ M {i} ℓ)
    (i : Fin r) (ℓ : Fin k) :
    0 ≤ ⌈(ρ ℓ : ℚ) / n⌉ - (rowCount M i ℓ : ℤ) - (Θ i ℓ : ℤ) := by
  have h1 : (Θ i ℓ : ℤ) ≤ etaRow n ρ M {i} ℓ := Int.ofNat_le.mpr (hΘ i ℓ)
  have h2 := etaRow_singleton_le_ceil_sub_rowCount hrow i ℓ
  linarith

private lemma approxEq_ceil_sub_eta_edge {r s k n : ℕ} (hn : 0 < n) {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} {Θ : Fin r → Fin k → ℕ}
    (hΘ : ∀ i ℓ, Θ i ℓ ≤ etaRow n ρ M {i} ℓ) (i : Fin r) (ℓ : Fin k) {x : ℕ}
    (hx : (x : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉ - (Θ i ℓ : ℤ)) :
    FloorRing.ApproxEq (x : ℚ) ((ρ ℓ : ℚ) / n) := by
  have hiff : FloorRing.ApproxEq (x : ℚ) ((ρ ℓ : ℚ) / n) ↔
      ⌊(ρ ℓ : ℚ) / n⌋ ≤ (x : ℤ) ∧ (x : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉ := by
    simpa using FloorRing.intCast_approxEq_iff (x : ℤ) ((ρ ℓ : ℚ) / n)
  rw [hiff]
  have h1 : (Θ i ℓ : ℤ) ≤ etaRow n ρ M {i} ℓ := Int.ofNat_le.mpr (hΘ i ℓ)
  by_cases hd : n ∣ ρ ℓ
  · have hce := ceil_rat_div_eq_floor_of_dvd hn hd
    rw [etaRow_of_dvd _ _ _ _ hd, Nat.cast_zero] at h1
    omega
  · have hce := ceil_rat_div_eq_floor_add_one_of_not_dvd hn hd
    have heta_le : (etaRow n ρ M {i} ℓ : ℤ) ≤ 1 := by
      exact_mod_cast etaRow_singleton_le_one n ρ M i ℓ
    omega

private lemma sum_fin_add_min_one {M₀ : Type*} [AddCommMonoid M₀] {s n : ℕ} (hs : s ≤ n)
    (g : Fin (s + min 1 (n - s)) → M₀) :
    ∑ j : Fin (s + min 1 (n - s)), g j =
      (∑ j : Fin s, g (Fin.castLE (Nat.le_add_right s _) j)) +
        if h : s < n then g ⟨s, by omega⟩ else 0 := by
  by_cases h : s < n
  · have hmin : s + min 1 (n - s) = s + 1 := by omega
    let g' : Fin (s + 1) → M₀ := fun j ↦ g (Fin.cast hmin.symm j)
    have heq : ∑ j : Fin (s + min 1 (n - s)), g j = ∑ j : Fin (s + 1), g' j :=
      Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ by simp [g']
    rw [heq, Fin.sum_univ_castSucc]
    simp only [h, ↓reduceDIte]
    congr 1
  · have hmin : s + min 1 (n - s) = s := by omega
    simp only [h, ↓reduceDIte, add_zero]
    exact Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ by simp [Fin.cast, Fin.castLE]

private def initialRowColEntry {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) (Θ : Fin r → Fin k → ℕ) (i : Fin r) (ℓ : Fin k) : ℕ :=
  (⌈(ρ ℓ : ℚ) / n⌉ - rowCount M i ℓ - Θ i ℓ).toNat

private def initialCornerEntry {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) (a b : Fin k → ℕ) (ℓ : Fin k) : ℕ :=
  ((a ℓ : ℤ) + b ℓ - ρ ℓ + totalCount M ℓ +
    (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋).toNat

private def initialMultiArray {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) (a b : Fin k → ℕ)
    (Θ₁ : Fin r → Fin k → ℕ) (Θ₂ : Fin s → Fin k → ℕ) :
    Fin (r + min 1 (n - r)) → Fin (s + min 1 (n - s)) → Multiset (Fin k) :=
  fun i j ↦
    if hi : i.1 < r then
      if hj : j.1 < s then {M ⟨i.1, hi⟩ ⟨j.1, hj⟩}
      else multisetOfCounts (initialRowColEntry n ρ M Θ₁ ⟨i.1, hi⟩)
    else
      if hj : j.1 < s then
        multisetOfCounts (initialRowColEntry n ρ (arrayTranspose M) Θ₂ ⟨j.1, hj⟩)
      else multisetOfCounts (initialCornerEntry n ρ M a b)

private lemma multiTranspose_initialMultiArray {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) (a b : Fin k → ℕ)
    (Θ₁ : Fin r → Fin k → ℕ) (Θ₂ : Fin s → Fin k → ℕ) :
    multiTranspose (initialMultiArray n ρ M a b Θ₁ Θ₂) =
      initialMultiArray n ρ (arrayTranspose M) b a Θ₂ Θ₁ := by
  funext j i
  rw [multiTranspose_apply, initialMultiArray, initialMultiArray]
  by_cases hj : j.1 < s <;> by_cases hi : i.1 < r
  · simp [hj, hi, arrayTranspose_apply]
  · simp [hj, hi]
  · simp [hj, hi, arrayTranspose_transpose]
  · simp only [hi, hj, ↓reduceDIte]
    congr 1
    funext ℓ
    simp only [initialCornerEntry, totalCount_arrayTranspose]
    congr 1
    ring

private lemma initialMultiArray_row_head {r s k n : ℕ} (hs : s ≤ n) {ρ : Fin k → ℕ}
    (M : Fin r → Fin s → Fin k) (a b : Fin k → ℕ)
    {Θ₁ : Fin r → Fin k → ℕ} (Θ₂ : Fin s → Fin k → ℕ)
    (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hΘ₁_le : ∀ i ℓ, Θ₁ i ℓ ≤ etaRow n ρ M {i} ℓ)
    {i : Fin (r + min 1 (n - r))} (hi : i.1 < r) (ℓ : Fin k) :
    (multiRowCount (initialMultiArray n ρ M a b Θ₁ Θ₂) i ℓ : ℤ) =
      if s < n then ⌈(ρ ℓ : ℚ) / n⌉ - Θ₁ ⟨i.1, hi⟩ ℓ
      else rowCount M ⟨i.1, hi⟩ ℓ := by
  let T := initialMultiArray n ρ M a b Θ₁ Θ₂
  change (multiRowCount T i ℓ : ℤ) = _
  rw [multiRowCount_def, sum_fin_add_min_one hs]
  have hmain : ∑ j : Fin s, (T i (Fin.castLE (Nat.le_add_right s _) j)).count ℓ =
      rowCount M ⟨i.1, hi⟩ ℓ := by
    rw [rowCount_eq_sum_ite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (Fin.castLE (Nat.le_add_right s (min 1 (n - s))) j).1 < s := j.2
    simp only [T, initialMultiArray, hi, hj, ↓reduceDIte, Multiset.count_singleton]
    split_ifs <;> simp_all
  rw [hmain]
  split_ifs with hs_lt
  · have hns : ¬ (⟨s, by omega⟩ : Fin (s + min 1 (n - s))).1 < s := lt_irrefl s
    have hlast : (T i ⟨s, by omega⟩).count ℓ =
        initialRowColEntry n ρ M Θ₁ ⟨i.1, hi⟩ ℓ := by
      simp only [T, initialMultiArray, hi, hns, ↓reduceDIte, count_multisetOfCounts]
    rw [hlast, Nat.cast_add, initialRowColEntry,
      Int.toNat_of_nonneg (edge_bound_sub_nonneg hrow hΘ₁_le ⟨i.1, hi⟩ ℓ)]
    ring
  · rw [add_zero]

private lemma initialMultiArray_row_tail {r s k n : ℕ} (hs : s ≤ n)
    {ρ : Fin k → ℕ} (M : Fin r → Fin s → Fin k) (a b : Fin k → ℕ)
    (Θ₁ : Fin r → Fin k → ℕ) {Θ₂ : Fin s → Fin k → ℕ}
    (hcol : ∀ j ℓ, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hΘ₂_le : ∀ j ℓ, Θ₂ j ℓ ≤ etaCol n ρ M {j} ℓ)
    (hΘ₂_col : ∀ ℓ, ∑ j : Fin s, (Θ₂ j ℓ : ℤ) = fSeq s n ρ b ℓ)
    (hab : ∀ ℓ, (ρ ℓ : ℤ) - totalCount M ℓ -
      (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (a ℓ : ℤ) + b ℓ)
    (hb_s : s = n → ∀ ℓ, b ℓ = 0)
    {i : Fin (r + min 1 (n - r))} (hi : ¬ i.1 < r) (ℓ : Fin k) :
    (multiRowCount (initialMultiArray n ρ M a b Θ₁ Θ₂) i ℓ : ℤ) =
      if s < n then (a ℓ : ℤ) + ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋
      else (ρ ℓ : ℤ) - totalCount M ℓ := by
  let T := initialMultiArray n ρ M a b Θ₁ Θ₂
  change (multiRowCount T i ℓ : ℤ) = _
  rw [multiRowCount_def, sum_fin_add_min_one hs]
  have hcol' : ∀ j ℓ', (rowCount (arrayTranspose M) j ℓ' : ℤ) ≤ ⌈(ρ ℓ' : ℚ) / n⌉ := by
    intro j ℓ'; simpa [rowCount_arrayTranspose] using hcol j ℓ'
  have hΘ₂' : ∀ j ℓ', Θ₂ j ℓ' ≤ etaRow n ρ (arrayTranspose M) {j} ℓ' := by
    intro j ℓ'; simpa [etaRow_arrayTranspose] using hΘ₂_le j ℓ'
  have hhead : ((∑ j : Fin s, (T i (Fin.castLE (Nat.le_add_right s _) j)).count ℓ : ℕ) : ℤ) =
      (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - totalCount M ℓ - fSeq s n ρ b ℓ := by
    have hpt : ∀ j : Fin s,
        ((T i (Fin.castLE (Nat.le_add_right s _) j)).count ℓ : ℤ) =
          ⌈(ρ ℓ : ℚ) / n⌉ - colCount M j ℓ - Θ₂ j ℓ := by
      intro j
      have hj : (Fin.castLE (Nat.le_add_right s (min 1 (n - s))) j).1 < s := j.2
      have hjeq : (⟨(Fin.castLE (Nat.le_add_right s (min 1 (n - s))) j).1, hj⟩ : Fin s) = j :=
        Fin.ext rfl
      simp only [T, initialMultiArray, hi, hj, ↓reduceDIte, count_multisetOfCounts,
        initialRowColEntry, hjeq]
      rw [Int.toNat_of_nonneg (edge_bound_sub_nonneg hcol' hΘ₂' j ℓ), rowCount_arrayTranspose]
    rw [Nat.cast_sum]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← Nat.cast_sum, ← totalCount_eq_sum_colCount, hΘ₂_col ℓ]
  split_ifs with hs_lt
  · have hns : ¬ (⟨s, by omega⟩ : Fin (s + min 1 (n - s))).1 < s := lt_irrefl s
    have hlast : (T i ⟨s, by omega⟩).count ℓ = initialCornerEntry n ρ M a b ℓ := by
      simp only [T, initialMultiArray, hi, hns, ↓reduceDIte, count_multisetOfCounts]
    have hnn : 0 ≤ (a ℓ : ℤ) + b ℓ - ρ ℓ + totalCount M ℓ +
        (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ := by
      have := hab ℓ; linarith
    rw [Nat.cast_add, hhead, hlast, initialCornerEntry, Int.toNat_of_nonneg hnn, fSeq_def]
    ring
  · have hs_eq : s = n := by omega
    have hsZ : (s : ℤ) = n := congrArg Nat.cast hs_eq
    rw [add_zero, hhead, fSeq_def, hb_s hs_eq ℓ, hsZ]
    ring

private lemma initialMultiArray_row_approxEq {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) (M : Fin r → Fin s → Fin k)
    {a b : Fin k → ℕ} (hFeas : IsFeasibleSeq n ρ M a b)
    {Θ₁ : Fin r → Fin k → ℕ} {Θ₂ : Fin s → Fin k → ℕ}
    (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hcol : ∀ j ℓ, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hΘ₁_le : ∀ i ℓ, Θ₁ i ℓ ≤ etaRow n ρ M {i} ℓ)
    (hΘ₂_le : ∀ j ℓ, Θ₂ j ℓ ≤ etaCol n ρ M {j} ℓ)
    (hΘ₂_col : ∀ ℓ, ∑ j : Fin s, (Θ₂ j ℓ : ℤ) = fSeq s n ρ b ℓ)
    (hMainR : ∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hfloor_s : s = n → ∀ (i : Fin r) (ℓ : Fin k), ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ))
    (i : Fin (r + min 1 (n - r))) (ℓ : Fin k) :
    FloorRing.ApproxEq
      ((multiRowCount (initialMultiArray n ρ M a b Θ₁ Θ₂) i ℓ : ℚ) /
        multiRowWeight n r (min 1 (n - r)) i)
      ((ρ ℓ : ℚ) / n) := by
  have hb_s : s = n → ∀ ℓ', b ℓ' = 0 := fun hs_eq ℓ' ↦ by
    have hle := hFeas.b_le_sub ℓ'
    rw [hs_eq, sub_self, zero_mul] at hle
    omega
  by_cases hi : i.1 < r
  · have hw : multiRowWeight n r (min 1 (n - r)) i = 1 := by
      by_cases hr_lt : r < n
      · exact multiRowWeight_of_lt (by omega)
      · exact multiRowWeight_full (by have := hsp.r_le; omega) i
    rw [hw, Nat.cast_one, div_one]
    have hrc := initialMultiArray_row_head hsp.s_le M a b Θ₂ hrow hΘ₁_le hi ℓ
    by_cases hs_lt : s < n
    · simp only [hs_lt, ↓reduceIte] at hrc
      exact approxEq_ceil_sub_eta_edge hsp.n_pos hΘ₁_le ⟨i.1, hi⟩ ℓ hrc
    · have hs_eq : s = n := by have := hsp.s_le; omega
      simp only [hs_lt, ↓reduceIte] at hrc
      have hiff : FloorRing.ApproxEq
          (multiRowCount (initialMultiArray n ρ M a b Θ₁ Θ₂) i ℓ : ℚ) ((ρ ℓ : ℚ) / n) ↔
          ⌊(ρ ℓ : ℚ) / n⌋ ≤ (multiRowCount (initialMultiArray n ρ M a b Θ₁ Θ₂) i ℓ : ℤ) ∧
            (multiRowCount (initialMultiArray n ρ M a b Θ₁ Θ₂) i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉ := by
        simpa using FloorRing.intCast_approxEq_iff
          (multiRowCount (initialMultiArray n ρ M a b Θ₁ Θ₂) i ℓ : ℤ) ((ρ ℓ : ℚ) / n)
      rw [hiff]
      have hlo := hfloor_s hs_eq ⟨i.1, hi⟩ ℓ
      have hhi := hrow ⟨i.1, hi⟩ ℓ
      omega
  · have hr_lt : r < n := by have := hsp.r_le; have := i.2; omega
    have hw_val : multiRowWeight n r (min 1 (n - r)) i = n - r := by
      have hi_eq : i.1 = r := by have := i.2; omega
      have hmin : min 1 (n - r) = 1 := by omega
      rw [multiRowWeight_def, ite_eq_left_iff.mpr (by omega), hmin]
      omega
    have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hr_lt
    rw [hw_val, approxEq_div_nat_iff hnr_pos]
    have h5 := (isFeasibleSeq_iff.mp hFeas).2.2.2.2.1
    have hrc := initialMultiArray_row_tail hsp.s_le M a b Θ₁ hcol hΘ₂_le hΘ₂_col
      h5 hb_s hi ℓ
    have ha_le := hFeas.a_le_sub ℓ
    have hcast : ((n - r : ℕ) : ℤ) = (n : ℤ) - r := by omega
    rw [hcast]
    by_cases hs_lt : s < n
    · simp only [hs_lt, ↓reduceIte] at hrc
      constructor <;> linarith
    · have hs_eq : s = n := by have := hsp.s_le; omega
      have hsZ : (s : ℤ) = n := congrArg Nat.cast hs_eq
      simp only [hs_lt, ↓reduceIte] at hrc
      have h5ℓ := h5 ℓ
      rw [hb_s hs_eq ℓ, Nat.cast_zero, add_zero, hsZ] at h5ℓ
      have hmR := hMainR ℓ
      constructor <;> linarith

private lemma initialMultiArray_cellCard {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) (M : Fin r → Fin s → Fin k)
    {a b : Fin k → ℕ} (hFeas : IsFeasibleSeq n ρ M a b)
    {Θ₁ : Fin r → Fin k → ℕ} {Θ₂ : Fin s → Fin k → ℕ}
    (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hcol : ∀ j ℓ, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hΘ₁_le : ∀ i ℓ, Θ₁ i ℓ ≤ etaRow n ρ M {i} ℓ)
    (hΘ₂_le : ∀ j ℓ, Θ₂ j ℓ ≤ etaCol n ρ M {j} ℓ)
    (hΘ₁_row : ∀ i, ∑ ℓ : Fin k, (Θ₁ i ℓ : ℤ) = ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n)
    (hΘ₂_row : ∀ j, ∑ ℓ : Fin k, (Θ₂ j ℓ : ℤ) = ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n)
    (i : Fin (r + min 1 (n - r))) (j : Fin (s + min 1 (n - s))) :
    multiCellCard (initialMultiArray n ρ M a b Θ₁ Θ₂) i j =
      multiRowWeight n r (min 1 (n - r)) i * multiColWeight n s (min 1 (n - s)) j := by
  rw [multiCellCard_def, initialMultiArray]
  have hw_row_lt : ∀ hi : i.1 < r, multiRowWeight n r (min 1 (n - r)) i = 1 := fun hi ↦ by
    by_cases hr_lt : r < n
    · exact multiRowWeight_of_lt (by omega)
    · exact multiRowWeight_full (by have := hsp.r_le; omega) i
  have hw_col_lt : ∀ hj : j.1 < s, multiColWeight n s (min 1 (n - s)) j = 1 := fun hj ↦ by
    by_cases hs_lt : s < n
    · exact multiColWeight_of_lt (by omega)
    · exact multiColWeight_full (by have := hsp.s_le; omega) j
  have hw_row_ge : ∀ hi : ¬ i.1 < r, multiRowWeight n r (min 1 (n - r)) i = n - r := fun hi ↦ by
    have hr_lt : r < n := by have := hsp.r_le; have := i.2; omega
    have hmin : min 1 (n - r) = 1 := by omega
    rw [multiRowWeight_def, ite_eq_left_iff.mpr (by omega), hmin]
    omega
  have hw_col_ge : ∀ hj : ¬ j.1 < s, multiColWeight n s (min 1 (n - s)) j = n - s := fun hj ↦ by
    have hs_lt : s < n := by have := hsp.s_le; have := j.2; omega
    have hmin : min 1 (n - s) = 1 := by omega
    rw [multiColWeight_def, ite_eq_left_iff.mpr (by omega), hmin]
    omega
  by_cases hi : i.1 < r <;> by_cases hj : j.1 < s
  · simp [hi, hj, hw_row_lt hi, hw_col_lt hj]
  · simp only [hi, hj, ↓reduceDIte, card_multisetOfCounts, hw_row_lt hi, hw_col_ge hj, one_mul]
    refine (Nat.cast_inj (R := ℤ)).mp ?_
    have hpt : ∀ ℓ : Fin k,
        (initialRowColEntry n ρ M Θ₁ ⟨i.1, hi⟩ ℓ : ℤ) =
          ⌈(ρ ℓ : ℚ) / n⌉ - rowCount M ⟨i.1, hi⟩ ℓ - Θ₁ ⟨i.1, hi⟩ ℓ := fun ℓ ↦ by
      rw [initialRowColEntry, Int.toNat_of_nonneg (edge_bound_sub_nonneg hrow hΘ₁_le ⟨i.1, hi⟩ ℓ)]
    have hrc : ∑ ℓ : Fin k, (rowCount M ⟨i.1, hi⟩ ℓ : ℤ) = s := by
      rw [← Nat.cast_sum, sum_rowCount_eq]
    rw [Nat.cast_sum]
    simp_rw [hpt, Finset.sum_sub_distrib, hrc, hΘ₁_row ⟨i.1, hi⟩]
    have hs_le : s ≤ n := hsp.s_le
    omega
  · simp only [hi, hj, ↓reduceDIte, card_multisetOfCounts, hw_row_ge hi, hw_col_lt hj, mul_one]
    refine (Nat.cast_inj (R := ℤ)).mp ?_
    have hcol' : ∀ j' ℓ', (rowCount (arrayTranspose M) j' ℓ' : ℤ) ≤ ⌈(ρ ℓ' : ℚ) / n⌉ := by
      intro j' ℓ'; simpa [rowCount_arrayTranspose] using hcol j' ℓ'
    have hΘ₂' : ∀ j' ℓ', Θ₂ j' ℓ' ≤ etaRow n ρ (arrayTranspose M) {j'} ℓ' := by
      intro j' ℓ'; simpa [etaRow_arrayTranspose] using hΘ₂_le j' ℓ'
    have hpt : ∀ ℓ : Fin k,
        (initialRowColEntry n ρ (arrayTranspose M) Θ₂ ⟨j.1, hj⟩ ℓ : ℤ) =
          ⌈(ρ ℓ : ℚ) / n⌉ - colCount M ⟨j.1, hj⟩ ℓ - Θ₂ ⟨j.1, hj⟩ ℓ := fun ℓ ↦ by
      rw [initialRowColEntry, Int.toNat_of_nonneg (edge_bound_sub_nonneg hcol' hΘ₂' ⟨j.1, hj⟩ ℓ),
        rowCount_arrayTranspose]
    have hcc : ∑ ℓ : Fin k, (colCount M ⟨j.1, hj⟩ ℓ : ℤ) = r := by
      rw [← Nat.cast_sum, sum_colCount_eq]
    rw [Nat.cast_sum]
    simp_rw [hpt, Finset.sum_sub_distrib, hcc, hΘ₂_row ⟨j.1, hj⟩]
    have hr_le : r ≤ n := hsp.r_le
    omega
  · simp only [hi, hj, ↓reduceDIte, card_multisetOfCounts, hw_row_ge hi, hw_col_ge hj]
    refine (Nat.cast_inj (R := ℤ)).mp ?_
    have hFeas_iff := isFeasibleSeq_iff.mp hFeas
    have hpt : ∀ ℓ : Fin k, (initialCornerEntry n ρ M a b ℓ : ℤ) =
        (a ℓ : ℤ) + b ℓ - ρ ℓ + totalCount M ℓ +
          (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ := fun ℓ ↦ by
      have hnn : 0 ≤ (a ℓ : ℤ) + b ℓ - ρ ℓ + totalCount M ℓ +
          (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ := by
        have := hFeas_iff.2.2.2.2.1 ℓ; linarith
      rw [initialCornerEntry, Int.toNat_of_nonneg hnn]
    have hsum_rhoZ : ∑ ℓ : Fin k, (ρ ℓ : ℤ) = (n : ℤ) * n := by
      rw [← Nat.cast_sum, hsp.sum_rho, sq, Nat.cast_mul]
    have hsum_totZ : ∑ ℓ : Fin k, (totalCount M ℓ : ℤ) = (r : ℤ) * s := by
      rw [← Nat.cast_sum, sum_totalCount_eq, Nat.cast_mul]
    rw [Nat.cast_sum]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_rhoZ,
      hsum_totZ, hFeas_iff.2.2.2.2.2.1, hFeas_iff.2.2.2.2.2.2]
    have hr_le : r ≤ n := hsp.r_le
    have hs_le : s ≤ n := hsp.s_le
    rw [Nat.cast_mul, show ((n - r : ℕ) : ℤ) = (n : ℤ) - r by omega,
      show ((n - s : ℕ) : ℤ) = (n : ℤ) - s by omega]
    ring

private lemma initialMultiArray_totalCount {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) (M : Fin r → Fin s → Fin k)
    {a b : Fin k → ℕ} (hFeas : IsFeasibleSeq n ρ M a b)
    {Θ₁ : Fin r → Fin k → ℕ} {Θ₂ : Fin s → Fin k → ℕ}
    (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hcol : ∀ j ℓ, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hΘ₁_le : ∀ i ℓ, Θ₁ i ℓ ≤ etaRow n ρ M {i} ℓ)
    (hΘ₂_le : ∀ j ℓ, Θ₂ j ℓ ≤ etaCol n ρ M {j} ℓ)
    (hΘ₁_col : ∀ ℓ, ∑ i : Fin r, (Θ₁ i ℓ : ℤ) = fSeq r n ρ a ℓ)
    (hΘ₂_col : ∀ ℓ, ∑ j : Fin s, (Θ₂ j ℓ : ℤ) = fSeq s n ρ b ℓ) (ℓ : Fin k) :
    multiTotalCount (initialMultiArray n ρ M a b Θ₁ Θ₂) ℓ = ρ ℓ := by
  let T := initialMultiArray n ρ M a b Θ₁ Θ₂
  have h5 := (isFeasibleSeq_iff.mp hFeas).2.2.2.2.1
  have hb_s : s = n → ∀ ℓ', b ℓ' = 0 := fun hs_eq ℓ' ↦ by
    have hle := hFeas.b_le_sub ℓ'
    rw [hs_eq, sub_self, zero_mul] at hle
    omega
  have ha_r : r = n → ∀ ℓ', a ℓ' = 0 := fun hr_eq ℓ' ↦ by
    have hle := hFeas.a_le_sub ℓ'
    rw [hr_eq, sub_self, zero_mul] at hle
    omega
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  by_cases hr_lt : r < n
  · rw [multiTotalCount_eq_sum_multiRowCount, sum_fin_add_min_one hsp.r_le]
    simp only [hr_lt, ↓reduceDIte, Nat.cast_add]
    have hhead :
        ((∑ i : Fin r, multiRowCount T (Fin.castLE (Nat.le_add_right r _) i) ℓ : ℕ) : ℤ) =
          ∑ i : Fin r, if s < n then ⌈(ρ ℓ : ℚ) / n⌉ - Θ₁ i ℓ else rowCount M i ℓ := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Fin.castLE (Nat.le_add_right r (min 1 (n - r))) i).1 < r := i.2
      have hieq : (⟨(Fin.castLE (Nat.le_add_right r (min 1 (n - r))) i).1, hi⟩ : Fin r) = i :=
        Fin.ext rfl
      simpa only [hieq] using initialMultiArray_row_head hsp.s_le M a b Θ₂ hrow hΘ₁_le hi ℓ
    have hns : ¬ (⟨r, by omega⟩ : Fin (r + min 1 (n - r))).1 < r := lt_irrefl r
    have htail := initialMultiArray_row_tail hsp.s_le M a b Θ₁ hcol hΘ₂_le hΘ₂_col
      h5 hb_s hns ℓ
    rw [hhead, htail]
    by_cases hs_lt : s < n
    · simp only [hs_lt, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, hΘ₁_col ℓ, fSeq_def]
      ring
    · simp only [hs_lt, ↓reduceIte]
      rw [← Nat.cast_sum, ← totalCount_eq_sum_rowCount]
      ring
  · have hs_lt : s < n := by have := hsp.min_lt_n; omega
    have hT_tr : multiTotalCount T ℓ =
        multiTotalCount (initialMultiArray n ρ (arrayTranspose M) b a Θ₂ Θ₁) ℓ := by
      rw [← multiTotalCount_multiTranspose, multiTranspose_initialMultiArray]
    rw [hT_tr, multiTotalCount_eq_sum_multiRowCount, sum_fin_add_min_one hsp.s_le]
    simp only [hs_lt, ↓reduceDIte, Nat.cast_add]
    have hcol' : ∀ j ℓ', (rowCount (arrayTranspose M) j ℓ' : ℤ) ≤ ⌈(ρ ℓ' : ℚ) / n⌉ := by
      intro j ℓ'; simpa [rowCount_arrayTranspose] using hcol j ℓ'
    have hrow' : ∀ i ℓ', (colCount (arrayTranspose M) i ℓ' : ℤ) ≤ ⌈(ρ ℓ' : ℚ) / n⌉ := by
      intro i ℓ'; simpa [colCount_arrayTranspose] using hrow i ℓ'
    have hΘ₂' : ∀ j ℓ', Θ₂ j ℓ' ≤ etaRow n ρ (arrayTranspose M) {j} ℓ' := by
      intro j ℓ'; simpa [etaRow_arrayTranspose] using hΘ₂_le j ℓ'
    have hΘ₁' : ∀ i ℓ', Θ₁ i ℓ' ≤ etaCol n ρ (arrayTranspose M) {i} ℓ' := by
      intro i ℓ'; simpa [etaCol_arrayTranspose] using hΘ₁_le i ℓ'
    have hhab' : ∀ ℓ', (ρ ℓ' : ℤ) - totalCount (arrayTranspose M) ℓ' -
        (2 * (n : ℤ) - s - r) * ⌊(ρ ℓ' : ℚ) / n⌋ ≤ (b ℓ' : ℤ) + a ℓ' := fun ℓ' ↦ by
      rw [totalCount_arrayTranspose]
      linarith [h5 ℓ']
    have hhead :
        ((∑ j : Fin s,
          multiRowCount (initialMultiArray n ρ (arrayTranspose M) b a Θ₂ Θ₁)
            (Fin.castLE (Nat.le_add_right s _) j) ℓ : ℕ) : ℤ) =
        ∑ j : Fin s, if r < n then ⌈(ρ ℓ : ℚ) / n⌉ - Θ₂ j ℓ else
          rowCount (arrayTranspose M) j ℓ := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (Fin.castLE (Nat.le_add_right s (min 1 (n - s))) j).1 < s := j.2
      have hjeq : (⟨(Fin.castLE (Nat.le_add_right s (min 1 (n - s))) j).1, hj⟩ : Fin s) = j :=
        Fin.ext rfl
      simpa only [hjeq] using
        initialMultiArray_row_head hsp.r_le (arrayTranspose M) b a Θ₁ hcol' hΘ₂' hj ℓ
    have hns : ¬ (⟨s, by omega⟩ : Fin (s + min 1 (n - s))).1 < s := lt_irrefl s
    have htail := initialMultiArray_row_tail hsp.r_le (arrayTranspose M) b a Θ₂ hrow'
      hΘ₁' hΘ₁_col hhab' ha_r hns ℓ
    rw [hhead, htail]
    simp only [hr_lt, ↓reduceIte]
    rw [← Nat.cast_sum, ← totalCount_eq_sum_rowCount, totalCount_arrayTranspose]
    ring

end InitialMultiArray

/-! ### 4. Repaired Lemma 2.1 and Sufficiency of Theorem 1.3 -/

section Claim1AndSufficiency

private lemma multiRowWeight_lt_eq_one {n r : ℕ} (hr : r ≤ n) {i : ℕ} (hi : i < r) :
    multiRowWeight n r (min 1 (n - r)) ⟨i, by omega⟩ = 1 := by
  by_cases hr_lt : r < n
  · exact multiRowWeight_of_lt (by dsimp; omega)
  · exact multiRowWeight_full (by omega) _

private lemma multiRowWeight_tail_eq_sub {n r : ℕ} (hr_lt : r < n) :
    multiRowWeight n r (min 1 (n - r)) ⟨r, by omega⟩ = n - r := by
  have hmin : min 1 (n - r) = 1 := by omega
  rw [multiRowWeight_def, ite_eq_left_iff.mpr (by dsimp; omega), hmin]
  omega

private lemma multiColWeight_lt_eq_one {n s : ℕ} (hs : s ≤ n) {j : ℕ} (hj : j < s) :
    multiColWeight n s (min 1 (n - s)) ⟨j, by omega⟩ = 1 := by
  rw [multiColWeight_def, ← multiRowWeight_def]
  exact multiRowWeight_lt_eq_one hs hj

private lemma multiColWeight_tail_eq_sub {n s : ℕ} (hs_lt : s < n) :
    multiColWeight n s (min 1 (n - s)) ⟨s, by omega⟩ = n - s := by
  rw [multiColWeight_def, ← multiRowWeight_def]
  exact multiRowWeight_tail_eq_sub hs_lt

/-- Initial `(r + min 1 (n - r)) × (s + min 1 (n - s))` multi-array completion assuming only the
row/column upper bounds, feasible sequence `(a, b)`, and equations (1) and (2)
(without assuming the lower bounds of `IsEquitableRhoLatinRect`). -/
theorem claim1_validMultiCompletion_of_upper {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) {M : Fin r → Fin s → Fin k}
    (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hcol : ∀ j ℓ, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    {a b : Fin k → ℕ} (hFeas : IsFeasibleSeq n ρ M a b)
    (hMainR : ∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hMainC : ∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hncondR : ∀ I : Finset (Fin r),
      ∑ ℓ : Fin k, ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤ (n : ℤ) * I.card)
    (hncondC : ∀ J : Finset (Fin s),
      ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤ (n : ℤ) * J.card) :
    ∃ T : Fin (r + min 1 (n - r)) → Fin (s + min 1 (n - s)) → Multiset (Fin k),
      IsValidMultiCompletion (Nat.le_add_right r (min 1 (n - r)))
        (Nat.le_add_right s (min 1 (n - s))) n ρ M T := by
  have hncondR' : ∀ I : Finset (Fin r),
      (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ≤
        ∑ ℓ : Fin k, min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ) :=
    fun I ↦ (ncond2_row_iff n ρ M a I).mp (hncondR I)
  have hncondC' : ∀ J : Finset (Fin s),
      (J.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ≤
        ∑ ℓ : Fin k, min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ) :=
    fun J ↦ (ncond2_col_iff n ρ M b J).mp (hncondC J)
  obtain ⟨Θ₁, hΘ₁_le, hΘ₁_row, hΘ₁_col⟩ := exists_row_edge_matrix_of_ncond2 hsp.profile M a
    (fSeq_one_nonneg hFeas) (isFeasibleSeq_iff.mp hFeas).2.2.2.2.2.1 hncondR'
  have hFeasT := isFeasibleSeq_arrayTranspose_iff.mpr hFeas
  have hncondC_tr : ∀ J : Finset (Fin s),
      (J.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ≤
        ∑ ℓ : Fin k, min (fSeq s n ρ b ℓ) (etaRow n ρ (arrayTranspose M) J ℓ : ℤ) := by
    intro J; simpa [etaRow_arrayTranspose] using hncondC' J
  obtain ⟨Θ₂, hΘ₂_le_tr, hΘ₂_row, hΘ₂_col⟩ := exists_row_edge_matrix_of_ncond2 hsp.profile
    (arrayTranspose M) b (fSeq_one_nonneg hFeasT)
    (isFeasibleSeq_iff.mp hFeasT).2.2.2.2.2.1 hncondC_tr
  have hΘ₂_le : ∀ j ℓ, Θ₂ j ℓ ≤ etaCol n ρ M {j} ℓ := by
    intro j ℓ; simpa [etaRow_arrayTranspose] using hΘ₂_le_tr j ℓ
  let T := initialMultiArray n ρ M a b Θ₁ Θ₂
  refine ⟨T, isValidMultiCompletion_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [multiExtendsRect_iff]
    intro i j
    simp [T, initialMultiArray, i.2, j.2]
  · exact initialMultiArray_totalCount hsp M hFeas hrow hcol hΘ₁_le hΘ₂_le hΘ₁_col hΘ₂_col
  · exact initialMultiArray_cellCard hsp M hFeas hrow hcol hΘ₁_le hΘ₂_le hΘ₁_row hΘ₂_row
  · exact initialMultiArray_row_approxEq hsp M hFeas hrow hcol hΘ₁_le hΘ₂_le hΘ₂_col hMainR
      (fun hs_eq ↦ floor_le_rowCount_of_s_eq_n hsp.profile hs_eq M hrow hncondR')
  · intro j ℓ
    have hcol' : ∀ j' ℓ', (rowCount (arrayTranspose M) j' ℓ' : ℤ) ≤ ⌈(ρ ℓ' : ℚ) / n⌉ := by
      intro j' ℓ'; simpa [rowCount_arrayTranspose] using hcol j' ℓ'
    have hrow' : ∀ i' ℓ', (colCount (arrayTranspose M) i' ℓ' : ℤ) ≤ ⌈(ρ ℓ' : ℚ) / n⌉ := by
      intro i' ℓ'; simpa [colCount_arrayTranspose] using hrow i' ℓ'
    have hΘ₁' : ∀ i' ℓ', Θ₁ i' ℓ' ≤ etaCol n ρ (arrayTranspose M) {i'} ℓ' := by
      intro i' ℓ'; simpa [etaCol_arrayTranspose] using hΘ₁_le i' ℓ'
    have hMainC' : ∀ ℓ', ((n : ℤ) - s) * ⌊(ρ ℓ' : ℚ) / n⌋ ≤
        (ρ ℓ' : ℤ) - totalCount (arrayTranspose M) ℓ' := by
      intro ℓ'; simpa [totalCount_arrayTranspose] using hMainC ℓ'
    have hfloor_r : r = n → ∀ (j' : Fin s) (ℓ' : Fin k),
        ⌊(ρ ℓ' : ℚ) / n⌋ ≤ (rowCount (arrayTranspose M) j' ℓ' : ℤ) := fun hr_eq j' ℓ' ↦ by
      simpa [rowCount_arrayTranspose] using
        floor_le_colCount_of_r_eq_n hsp.profile hr_eq M hcol hncondC' j' ℓ'
    have hT_approx := initialMultiArray_row_approxEq (isStandingParams_swap.mpr hsp)
      (arrayTranspose M) hFeasT hcol' hrow' hΘ₂_le_tr hΘ₁' hΘ₁_col hMainC' hfloor_r j ℓ
    rw [← multiTranspose_initialMultiArray, multiRowCount_multiTranspose] at hT_approx
    simpa only [multiColWeight_def, multiRowWeight_def] using hT_approx

/-- Specialization of `claim1_validMultiCompletion_of_upper` to an equitable `ρ`-Latin rectangle
`M`. -/
theorem claim1_validMultiCompletion {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) {M : Fin r → Fin s → Fin k}
    (hM : IsEquitableRhoLatinRect n ρ M) {a b : Fin k → ℕ} (hFeas : IsFeasibleSeq n ρ M a b)
    (hMainR : ∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hMainC : ∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hncondR : ∀ I : Finset (Fin r),
      ∑ ℓ : Fin k, ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤ (n : ℤ) * I.card)
    (hncondC : ∀ J : Finset (Fin s),
      ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤ (n : ℤ) * J.card) :
    ∃ T : Fin (r + min 1 (n - r)) → Fin (s + min 1 (n - s)) → Multiset (Fin k),
      IsValidMultiCompletion (Nat.le_add_right r (min 1 (n - r)))
        (Nat.le_add_right s (min 1 (n - s))) n ρ M T :=
  claim1_validMultiCompletion_of_upper hsp hM.rowCount_le_ceil hM.colCount_le_ceil
    hFeas hMainR hMainC hncondR hncondC

/-- **Repaired Lemma 2.1** (`arXiv_Embedding_Equitable_Rectangles.tex:368-484`): constructs a
`min n (r + 1) × min n (s + 1)` multi-array `T` extending `M` with total symbol counts `ρ ℓ`, cell
cardinalities `n - s`, `n - r`, `(n - r)(n - s)` on the added border, `FloorRing.ApproxEq` for every
row `i ∈ Fin r` and column `j ∈ Fin s`, and normalized `FloorRing.ApproxEq` on the added row
(when `r < n`) and added column (when `s < n`). -/
theorem claim1 {r s k n : ℕ} {ρ : Fin k → ℕ} (hsp : IsStandingParams r s n k ρ)
    {M : Fin r → Fin s → Fin k} (hM : IsEquitableRhoLatinRect n ρ M) {a b : Fin k → ℕ}
    (hFeas : IsFeasibleSeq n ρ M a b)
    (hMainR : ∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hMainC : ∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hncondR : ∀ I : Finset (Fin r),
      ∑ ℓ : Fin k, ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤ (n : ℤ) * I.card)
    (hncondC : ∀ J : Finset (Fin s),
      ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤ (n : ℤ) * J.card) :
    ∃ T : Fin (min n (r + 1)) → Fin (min n (s + 1)) → Multiset (Fin k),
      MultiExtendsRect (le_min hsp.r_le (Nat.le_succ r)) (le_min hsp.s_le (Nat.le_succ s)) M T ∧
      (∀ ℓ : Fin k, multiTotalCount T ℓ = ρ ℓ) ∧
      (∀ i : Fin r, paddedMultiCellCard T i.1 s = n - s) ∧
      (∀ j : Fin s, paddedMultiCellCard T r j.1 = n - r) ∧
      (paddedMultiCellCard T r s = (n - r) * (n - s)) ∧
      (∀ (i : Fin r) (ℓ : Fin k),
        FloorRing.ApproxEq
          (multiRowCount T
            ⟨i.1, lt_min (lt_of_lt_of_le i.2 hsp.r_le) (Nat.lt_succ_of_le i.2.le)⟩ ℓ : ℚ)
          ((ρ ℓ : ℚ) / n)) ∧
      (∀ (j : Fin s) (ℓ : Fin k),
        FloorRing.ApproxEq
          (multiColCount T
            ⟨j.1, lt_min (lt_of_lt_of_le j.2 hsp.s_le) (Nat.lt_succ_of_le j.2.le)⟩ ℓ : ℚ)
          ((ρ ℓ : ℚ) / n)) ∧
      (r < n → ∀ ℓ : Fin k,
        FloorRing.ApproxEq ((paddedMultiRowCount T r ℓ : ℚ) / ((n - r : ℕ) : ℚ))
          ((ρ ℓ : ℚ) / n)) ∧
      (s < n → ∀ ℓ : Fin k,
        FloorRing.ApproxEq ((paddedMultiColCount T s ℓ : ℚ) / ((n - s : ℕ) : ℚ))
          ((ρ ℓ : ℚ) / n)) := by
  obtain ⟨T₀, hT₀⟩ := claim1_validMultiCompletion hsp hM hFeas hMainR hMainC hncondR hncondC
  obtain ⟨hExt, hTot, hCard, hRowA, hColA⟩ := isValidMultiCompletion_iff.mp hT₀
  have hr_dim : r + min 1 (n - r) = min n (r + 1) := by have := hsp.r_le; omega
  have hs_dim : s + min 1 (n - s) = min n (s + 1) := by have := hsp.s_le; omega
  let T : Fin (min n (r + 1)) → Fin (min n (s + 1)) → Multiset (Fin k) :=
    fun i j ↦ T₀ (Fin.cast hr_dim.symm i) (Fin.cast hs_dim.symm j)
  have hrow_eq : ∀ (i : Fin (min n (r + 1))) (ℓ : Fin k),
      multiRowCount T i ℓ = multiRowCount T₀ (Fin.cast hr_dim.symm i) ℓ := fun i ℓ ↦ by
    rw [multiRowCount_def, multiRowCount_def]
    exact Fintype.sum_equiv (finCongr hs_dim.symm) _ _ fun j ↦ rfl
  have hcol_eq : ∀ (j : Fin (min n (s + 1))) (ℓ : Fin k),
      multiColCount T j ℓ = multiColCount T₀ (Fin.cast hs_dim.symm j) ℓ := fun j ℓ ↦ by
    rw [multiColCount_def, multiColCount_def]
    exact Fintype.sum_equiv (finCongr hr_dim.symm) _ _ fun i ↦ rfl
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [multiExtendsRect_iff]
    intro i j
    simpa [T, Fin.cast, Fin.castLE] using (multiExtendsRect_iff.mp hExt) i j
  · intro ℓ
    rw [multiTotalCount_eq_sum_multiRowCount, ← hTot ℓ, multiTotalCount_eq_sum_multiRowCount]
    simp_rw [hrow_eq]
    exact Fintype.sum_equiv (finCongr hr_dim.symm) _ _ fun i ↦ rfl
  · intro i
    rw [paddedMultiCellCard_def]
    by_cases hs_lt : s < n
    · have hi : i.1 < min n (r + 1) :=
        lt_min (lt_of_lt_of_le i.2 hsp.r_le) (Nat.lt_succ_of_le i.2.le)
      have hs' : s < min n (s + 1) := lt_min hs_lt (Nat.lt_succ_self s)
      simp only [hi, hs', and_self, ↓reduceDIte]
      have hc := hCard ⟨i.1, by omega⟩ ⟨s, by omega⟩
      rw [multiRowWeight_lt_eq_one hsp.r_le i.2, multiColWeight_tail_eq_sub hs_lt,
        one_mul, multiCellCard_def] at hc
      simpa [T, Fin.cast] using hc
    · have hns : ¬ (i.1 < min n (r + 1) ∧ s < min n (s + 1)) :=
        fun h ↦ hs_lt (lt_of_lt_of_le h.2 (min_le_left _ _))
      simp only [hns, ↓reduceDIte]
      have := hsp.s_le
      omega
  · intro j
    rw [paddedMultiCellCard_def]
    by_cases hr_lt : r < n
    · have hr' : r < min n (r + 1) := lt_min hr_lt (Nat.lt_succ_self r)
      have hj : j.1 < min n (s + 1) :=
        lt_min (lt_of_lt_of_le j.2 hsp.s_le) (Nat.lt_succ_of_le j.2.le)
      simp only [hr', hj, and_self, ↓reduceDIte]
      have hc := hCard ⟨r, by omega⟩ ⟨j.1, by omega⟩
      rw [multiRowWeight_tail_eq_sub hr_lt, multiColWeight_lt_eq_one hsp.s_le j.2,
        mul_one, multiCellCard_def] at hc
      simpa [T, Fin.cast] using hc
    · have hnr : ¬ (r < min n (r + 1) ∧ j.1 < min n (s + 1)) :=
        fun h ↦ hr_lt (lt_of_lt_of_le h.1 (min_le_left _ _))
      simp only [hnr, ↓reduceDIte]
      have := hsp.r_le
      omega
  · rw [paddedMultiCellCard_def]
    by_cases hlt : r < n ∧ s < n
    · have hr' : r < min n (r + 1) := lt_min hlt.1 (Nat.lt_succ_self r)
      have hs' : s < min n (s + 1) := lt_min hlt.2 (Nat.lt_succ_self s)
      simp only [hr', hs', and_self, ↓reduceDIte]
      have hc := hCard ⟨r, by omega⟩ ⟨s, by omega⟩
      rw [multiRowWeight_tail_eq_sub hlt.1, multiColWeight_tail_eq_sub hlt.2,
        multiCellCard_def] at hc
      simpa [T, Fin.cast] using hc
    · have hnot : ¬ (r < min n (r + 1) ∧ s < min n (s + 1)) := fun h ↦
        hlt ⟨lt_of_lt_of_le h.1 (min_le_left _ _), lt_of_lt_of_le h.2 (min_le_left _ _)⟩
      simp only [hnot, ↓reduceDIte]
      have := hsp.r_le
      have := hsp.s_le
      rcases not_and_or.mp hlt with hnr | hns
      · rw [show n - r = 0 by omega, zero_mul]
      · rw [show n - s = 0 by omega, mul_zero]
  · intro i ℓ
    rw [hrow_eq]
    have ha := hRowA ⟨i.1, by omega⟩ ℓ
    rw [multiRowWeight_lt_eq_one hsp.r_le i.2, Nat.cast_one, div_one] at ha
    exact ha
  · intro j ℓ
    rw [hcol_eq]
    have ha := hColA ⟨j.1, by omega⟩ ℓ
    rw [multiColWeight_lt_eq_one hsp.s_le j.2, Nat.cast_one, div_one] at ha
    exact ha
  · intro hr_lt ℓ
    have hr' : r < min n (r + 1) := lt_min hr_lt (Nat.lt_succ_self r)
    rw [paddedMultiRowCount_def]
    simp only [hr', ↓reduceDIte]
    rw [hrow_eq]
    have ha := hRowA ⟨r, by omega⟩ ℓ
    rw [multiRowWeight_tail_eq_sub hr_lt] at ha
    exact ha
  · intro hs_lt ℓ
    have hs' : s < min n (s + 1) := lt_min hs_lt (Nat.lt_succ_self s)
    rw [paddedMultiColCount_def]
    simp only [hs', ↓reduceDIte]
    rw [hcol_eq]
    have ha := hColA ⟨s, by omega⟩ ℓ
    rw [multiColWeight_tail_eq_sub hs_lt] at ha
    exact ha

/-- **Repaired Lemma 2.2** (`arXiv_Embedding_Equitable_Rectangles.tex:487-511`):
under the Section 2.3 standing assumptions (`IsStandingParams`, `IsEquitableRhoLatinRect`,
feasible sequence `(a, b)`, and equations (1) and (2)), for every
`min 1 (n - r) ≤ v ≤ n - r` and `min 1 (n - s) ≤ w ≤ n - s`, there exists a valid
`(r + v) × (s + w)` multi-array completion `P` extending `M`. -/
theorem claim2 {r s k n : ℕ} {ρ : Fin k → ℕ} (hsp : IsStandingParams r s n k ρ)
    {M : Fin r → Fin s → Fin k} (hM : IsEquitableRhoLatinRect n ρ M) {a b : Fin k → ℕ}
    (hFeas : IsFeasibleSeq n ρ M a b)
    (hMainR : ∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hMainC : ∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hncondR : ∀ I : Finset (Fin r),
      ∑ ℓ : Fin k, ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤ (n : ℤ) * I.card)
    (hncondC : ∀ J : Finset (Fin s),
      ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤ (n : ℤ) * J.card)
    {v w : ℕ} (hv0 : min 1 (n - r) ≤ v) (hv : v ≤ n - r)
    (hw0 : min 1 (n - s) ≤ w) (hw : w ≤ n - s) :
    ∃ P : Fin (r + v) → Fin (s + w) → Multiset (Fin k),
      IsValidMultiCompletion (Nat.le_add_right r v) (Nat.le_add_right s w) n ρ M P := by
  obtain ⟨T, hT⟩ := claim1_validMultiCompletion hsp hM hFeas hMainR hMainC hncondR hncondC
  exact claim2_of_base hsp.r_le hsp.s_le hT hv0 hv hw0 hw

/-- **Sufficiency of Theorem 1.3 (upper-bound version)**
(`arXiv_Embedding_Equitable_Rectangles.tex:208-220, 485`): if `M` satisfies the row/column upper
bounds and admits a feasible sequence `(a, b)` satisfying equations (1) and (2),
then `M` extends to an `n × n` equitable `ρ`-Latin square. -/
theorem main2_sufficiency_of_upper {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) {M : Fin r → Fin s → Fin k}
    (hrow : ∀ i ℓ, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    (hcol : ∀ j ℓ, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉)
    {a b : Fin k → ℕ} (hFeas : IsFeasibleSeq n ρ M a b)
    (hMainR : ∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hMainC : ∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hncondR : ∀ I : Finset (Fin r),
      ∑ ℓ : Fin k, ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤ (n : ℤ) * I.card)
    (hncondC : ∀ J : Finset (Fin s),
      ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤ (n : ℤ) * J.card) :
    ∃ N : Fin n → Fin n → Fin k,
      ExtendsRect hsp.r_le hsp.s_le M N ∧ IsEquitableRhoLatinSquare n ρ N := by
  obtain ⟨T, hT⟩ := claim1_validMultiCompletion_of_upper hsp hrow hcol hFeas hMainR hMainC
    hncondR hncondC
  exact exists_square_of_valid_initial_multiCompletion hsp.n_pos hsp.r_le hsp.s_le hT

/-- **Sufficiency of Theorem 1.3** (`arXiv_Embedding_Equitable_Rectangles.tex:208-220, 485`):
an `r × s` equitable `ρ`-Latin rectangle `M` satisfying equations (1) and (2)
for a feasible sequence `(a, b)` extends to an `n × n` equitable `ρ`-Latin square. -/
theorem main2_sufficiency {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) {M : Fin r → Fin s → Fin k}
    (hM : IsEquitableRhoLatinRect n ρ M) {a b : Fin k → ℕ} (hFeas : IsFeasibleSeq n ρ M a b)
    (hMainR : ∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hMainC : ∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ)
    (hncondR : ∀ I : Finset (Fin r),
      ∑ ℓ : Fin k, ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤ (n : ℤ) * I.card)
    (hncondC : ∀ J : Finset (Fin s),
      ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤ (n : ℤ) * J.card) :
    ∃ N : Fin n → Fin n → Fin k,
      ExtendsRect hsp.r_le hsp.s_le M N ∧ IsEquitableRhoLatinSquare n ρ N :=
  main2_sufficiency_of_upper hsp hM.rowCount_le_ceil hM.colCount_le_ceil
    hFeas hMainR hMainC hncondR hncondC

end Claim1AndSufficiency

end Papers.arxiv_2606_26335
