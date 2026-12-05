module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import Papers.arxiv_2607_27961.CubicLP
public import Papers.arxiv_2607_27961.GridEncoding
public import Papers.arxiv_2607_27961.KhachiyanLP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_27961.RoundedEllipsoid

/-!
# Homogenized Integer LP Queries and Support Filtering for Algorithm 1

This module constructs the homogenized integer-coefficient LP systems encoding `P(Ω) ≠ ∅` and
`α ∈ L(f_v)` for a discrete `#EO` grid `G : EncodedEOGrid`, proves exact equivalence with the
real polytope `polytope Ω` via Farkas' lemma, and proves polynomial-time computability of the
`O(n · s)` LP-query support filter (`lpFilterSupports`) invoked in lines 1–5 of Algorithm 1.

## Main definitions

- `Papers.arxiv_2607_27961.lpFeasibilitySystem`, `lpSupportQuery`, `lpFilterSupports`,
  `lpQueryCount`.

## Main results

- `Papers.arxiv_2607_27961.lpFeasibility_of_exists_real`: real-to-rational feasibility bridge
  via Farkas' lemma.
- `Papers.arxiv_2607_27961.lpFeasibilitySystem_mem_iff`,
  `Papers.arxiv_2607_27961.lpSupportQuery_mem_iff`: exact LP characterization of `P(Ω) ≠ ∅`
  and `L(f_v)`.
- `Papers.arxiv_2607_27961.lpQueryCount_le`: at most `n · s + 1` LP queries.
- `Papers.arxiv_2607_27961.computableInPolyTime_lpFeasibilitySystem`,
  `Papers.arxiv_2607_27961.computableInPolyTime_lpSupportQuery`,
  `Papers.arxiv_2607_27961.computableInPolyTime_lpFilterSupports`.
-/

public section

namespace Papers.arxiv_2607_27961

open Finset Matrix Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 3: Homogenized integer LP builder and real-to-rational equivalence -/

/-- Real-to-rational feasibility bridge via Farkas' lemma: any integer linear inequality system
admitting a real solution belongs to `Cslib.Complexity.LPFeasibility`. -/
theorem lpFeasibility_of_exists_real {C : List LinearInequality} {N : ℕ}
    (hrow : ∀ c ∈ C, c.coeffs.length ≤ N) (x : Fin N → ℝ)
    (hx : ∀ c ∈ C, ∑ j : Fin N, (c.coeffs.getD j.1 0 : ℝ) * x j ≤ (c.bound : ℝ)) :
    C ∈ LPFeasibility := by
  by_contra hinfeas
  set L := max N (LPFeasibility.encSystem C).length
  have hrowL : ∀ c ∈ C, c.coeffs.length ≤ L := fun c hc ↦ (hrow c hc).trans (le_max_left _ _)
  have hno : ¬∃ xQ : Fin L → ℚ,
      (LPFeasibility.matrix C L).map (Int.cast : ℤ → ℚ) *ᵥ xQ ≤
        fun i ↦ (LPFeasibility.rhs C i : ℚ) :=
    fun h ↦ hinfeas ((LPFeasibility.mem_iff_exists_mulVec_le hrowL).mpr h)
  have hA : ∀ (i : Fin C.length) (j : Fin L), |LPFeasibility.matrix C L i j| ≤ ((2 ^ L : ℕ) : ℤ) :=
    fun i j ↦ by
      simp only [LPFeasibility.matrix, Matrix.of_apply]
      by_cases hj : j.1 < C[i.1].coeffs.length
      · rw [list_getD_eq_getElem _ _ hj]
        exact (abs_entry_le_two_pow_len (List.getElem_mem i.2)
          (Or.inl (List.getElem_mem hj))).trans
          (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj), Option.getD_none,
          abs_zero]
        positivity
  have hb : ∀ i : Fin C.length, |LPFeasibility.rhs C i| ≤ ((2 ^ L : ℕ) : ℤ) := fun i ↦
    (abs_entry_le_two_pow_len (List.getElem_mem i.2) (Or.inr rfl)).trans
      (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  obtain ⟨y, hy, hyA, hyb, -⟩ := exists_int_farkas_certificate hA hb hno
  let xL : Fin L → ℝ := fun j ↦ if h : j.1 < N then x ⟨j.1, h⟩ else 0
  let yR : Fin C.length → ℝ := fun i ↦ (y i : ℝ)
  have hyR : ∀ i, 0 ≤ yR i := fun i ↦ by dsimp only [yR]; exact_mod_cast hy i
  have hrow_le : ∀ i : Fin C.length,
      ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ xL) i ≤
        (LPFeasibility.rhs C i : ℝ) := fun i ↦ by
    have hci := hx C[i.1] (List.getElem_mem i.2)
    have hsum : ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ xL) i =
        ∑ j : Fin N, (C[i.1].coeffs.getD j.1 0 : ℝ) * x j := by
      simp only [mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply, xL]
      let emb : Fin N ↪ Fin L :=
        ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 (le_max_left _ _)⟩,
          fun a b h ↦ Fin.ext (by simpa using h)⟩
      have hemb : ∀ k, (emb k).1 = k.1 := fun _ ↦ rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hemb j, j.2, ↓reduceDIte]
      · intro j _ hj
        have hge : ¬j.1 < N := fun hlt ↦ hj (by
          rw [Finset.mem_map]
          exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
    rw [hsum]; exact hci
  have hzero : yR ⬝ᵥ ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ xL) = 0 := by
    rw [dotProduct_mulVec]
    have h0 : yR ᵥ* (LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) = 0 := by
      funext j
      have h := congrFun hyA j
      simp only [vecMul, dotProduct, map_apply, Pi.zero_apply, yR] at h ⊢
      exact_mod_cast h
    rw [h0, zero_dotProduct]
  have hle : yR ⬝ᵥ ((LPFeasibility.matrix C L).map (Int.cast : ℤ → ℝ) *ᵥ xL) ≤
      yR ⬝ᵥ (fun i ↦ (LPFeasibility.rhs C i : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_le i) (hyR i)
  have hlt : yR ⬝ᵥ (fun i ↦ (LPFeasibility.rhs C i : ℝ)) < 0 := by
    simp only [dotProduct, yR]; exact_mod_cast hyb
  linarith

/-- Starting flat variable index of vertex `u`'s support entries in `G`. -/
def varOffset (G : EncodedEOGrid) (u : ℕ) : ℕ :=
  ((G.2.2.take u).map List.length).sum

/-- Total number of `λ_{v, α}` support variables in `G`. -/
def totalVars (G : EncodedEOGrid) : ℕ :=
  (G.2.2.map List.length).sum

/-- Total number of LP queries made by Algorithm 1 on `G` (`1` feasibility check plus one query
per support element). -/
def lpQueryCount (G : EncodedEOGrid) : ℕ :=
  1 + totalVars G

theorem lpQueryCount_le {G : EncodedEOGrid} {s : ℕ}
    (hs : ∀ S ∈ G.2.2, S.length ≤ s) :
    lpQueryCount G ≤ G.2.2.length * s + 1 := by
  unfold lpQueryCount totalVars
  suffices h : (G.2.2.map List.length).sum ≤ G.2.2.length * s by omega
  generalize G.2.2 = ss at hs ⊢
  induction ss with
  | nil => simp
  | cons S rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hS := hs S (List.mem_cons_self ..)
    have hr := ih fun T hT ↦ hs T (List.mem_cons_of_mem _ hT)
    omega

/-- Single-coordinate linear inequality `coeff * x_j ≤ bound` of length `dim`. -/
def lpUnitRow (dim j : ℕ) (coeff bound : ℤ) : LinearInequality :=
  ⟨(List.range dim).map fun i ↦ if decide (i = j) then coeff else 0, bound⟩

/-- Coefficient list for vertex normalization constraint `±(∑_k μ_{u,k} - t) ≤ 0`. -/
def lpVertexCoeffs (G : EncodedEOGrid) (u : ℕ) (sign : ℤ) : List ℤ :=
  let off := varOffset G u
  let len := (G.2.2.getD u []).length
  (-sign) :: (List.range (totalVars G)).map fun j ↦
    if decide (off ≤ j) && decide (j < off + len) then sign else 0

/-- Contribution of half-edge port `vp = (u, p)` to variable column `j`. -/
def lpEdgeTerm (G : EncodedEOGrid) (vp : ℕ × ℕ) (j : ℕ) : ℤ :=
  let off := varOffset G vp.1
  let S := G.2.2.getD vp.1 []
  if decide (off ≤ j) && decide (j < off + S.length) then
    if (S.getD (j - off) ([], (0, 0))).1.getD vp.2 false then 1 else 0
  else 0

/-- Coefficient list for edge consistency constraint `±(∑ α(e_0) μ + ∑ α(e_1) μ - t) ≤ 0`. -/
def lpEdgeCoeffs (G : EncodedEOGrid) (ep : (ℕ × ℕ) × (ℕ × ℕ)) (sign : ℤ) : List ℤ :=
  (-sign) :: (List.range (totalVars G)).map fun j ↦
    sign * (lpEdgeTerm G ep.1 j + lpEdgeTerm G ep.2 j)

/-- Homogenized integer linear-inequality system encoding `P(Ω) ≠ ∅`. -/
def lpFeasibilitySystem (G : EncodedEOGrid) : List LinearInequality :=
  let tot := totalVars G
  let dim := 1 + tot
  [lpUnitRow dim 0 (-1) (-1)] ++
    ((List.range tot).map fun j ↦ lpUnitRow dim (1 + j) (-1) 0) ++
    ((List.range G.1.1).flatMap fun u ↦ [⟨lpVertexCoeffs G u 1, 0⟩, ⟨lpVertexCoeffs G u (-1),
      0⟩]) ++
    (G.2.1.flatMap fun ep ↦ [⟨lpEdgeCoeffs G ep 1, 0⟩, ⟨lpEdgeCoeffs G ep (-1), 0⟩])

/-- Homogenized LP query encoding `∃ λ ∈ P(Ω), λ_{v, α_idx} > 0` (Algorithm 1, line 3). -/
def lpSupportQuery (G : EncodedEOGrid) (v idx : ℕ) : List LinearInequality :=
  lpUnitRow (1 + totalVars G) (1 + varOffset G v + idx) (-1) (-1) :: lpFeasibilitySystem G

/-- Algorithm 1 lines 2–5: filter each vertex support to the LP-feasible support `L(f_v)` using
Khachiyan's polynomial-time LP decider. -/
def lpFilterSupports (G : EncodedEOGrid) : List (List (List Bool)) :=
  (List.range G.1.1).map fun v ↦
    let S := G.2.2.getD v []
    ((List.range S.length).filter fun idx ↦ khachiyanDecide (lpSupportQuery G v idx)).map
      fun idx ↦ (S.getD idx ([], (0, 0))).1

lemma lpFilterSupports_length (G : EncodedEOGrid) :
    (lpFilterSupports G).length = G.1.1 := by
  simp [lpFilterSupports]

lemma lpFilterSupports_getD (G : EncodedEOGrid) {v : ℕ} (hv : v < G.1.1) :
    (lpFilterSupports G).getD v [] =
      let S := G.2.2.getD v []
      ((List.range S.length).filter fun idx ↦ khachiyanDecide (lpSupportQuery G v idx)).map
        fun idx ↦ (S.getD idx ([], (0, 0))).1 := by
  rw [list_getD_eq_getElem _ _ (by rw [lpFilterSupports_length]; exact hv)]
  simp [lpFilterSupports]

private lemma varOffset_add_len_le {G : EncodedEOGrid} {u : ℕ} (hu : u < G.2.2.length) :
    varOffset G u + (G.2.2.getD u []).length ≤ totalVars G := by
  unfold varOffset totalVars
  have htake : G.2.2.take (u + 1) = G.2.2.take u ++ [G.2.2[u]] :=
    List.take_succ_eq_append_getElem hu
  have hpref : G.2.2 = G.2.2.take (u + 1) ++ G.2.2.drop (u + 1) := (List.take_append_drop _ _).symm
  rw [list_getD_eq_getElem _ _ hu]
  conv_rhs => rw [hpref, htake]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  omega

private lemma varOffset_lt_of_lt {G : EncodedEOGrid} {u₁ u₂ : ℕ}
    (h12 : u₁ < u₂) (hu₁ : u₁ < G.2.2.length) :
    varOffset G u₁ + (G.2.2.getD u₁ []).length ≤ varOffset G u₂ := by
  unfold varOffset
  have htake : G.2.2.take (u₁ + 1) = G.2.2.take u₁ ++ [G.2.2[u₁]] :=
    List.take_succ_eq_append_getElem hu₁
  have hsub : G.2.2.take (u₁ + 1) <+: G.2.2.take u₂ := by
    rw [show u₁ + 1 = min (u₁ + 1) u₂ by omega, ← List.take_take]
    exact List.take_prefix _ _
  obtain ⟨rest, hrest⟩ := hsub
  rw [list_getD_eq_getElem _ _ hu₁, ← hrest, htake]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  omega

private lemma varIdx_inj {G : EncodedEOGrid} {u₁ u₂ k₁ k₂ : ℕ}
    (hu₁ : u₁ < G.2.2.length) (hu₂ : u₂ < G.2.2.length)
    (hk₁ : k₁ < (G.2.2.getD u₁ []).length) (hk₂ : k₂ < (G.2.2.getD u₂ []).length)
    (heq : varOffset G u₁ + k₁ = varOffset G u₂ + k₂) : u₁ = u₂ ∧ k₁ = k₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · have := varOffset_lt_of_lt hlt hu₁; omega
  · exact ⟨rfl, by omega⟩
  · have := varOffset_lt_of_lt hgt hu₂; omega

private lemma lpFeasibilitySystem_row_len (G : EncodedEOGrid) :
    ∀ c ∈ lpFeasibilitySystem G, c.coeffs.length ≤ 1 + totalVars G := by
  intro c hc
  simp only [lpFeasibilitySystem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap] at hc
  rcases hc with (((rfl | ⟨j, -, rfl⟩) | ⟨u, -, rfl | rfl⟩) | ⟨ep, -, rfl | rfl⟩)
  all_goals simp [lpUnitRow, lpVertexCoeffs, lpEdgeCoeffs]

private lemma sum_fin_unitRow {R : Type*} [CommRing R] {dim j : ℕ} (hj : j < dim)
    (coeff bound : ℤ) (x : Fin dim → R) :
    ∑ i : Fin dim, ((lpUnitRow dim j coeff bound).coeffs.getD i.1 0 : R) * x i =
      (coeff : R) * x ⟨j, hj⟩ := by
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · rw [list_getD_eq_getElem _ _ (by simp [lpUnitRow, hj])]
    simp [lpUnitRow]
  · intro i _ hne
    have hne' : i.1 ≠ j := fun h ↦ hne (Fin.ext h)
    rw [list_getD_eq_getElem _ _ (by simp [lpUnitRow, i.2])]
    simp [lpUnitRow, hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_fin_succ_eq {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin (1 + n) → R) :
    ∑ i : Fin (1 + n), f i = f ⟨0, by omega⟩ + ∑ j : Fin n, f ⟨1 + j.1, by omega⟩ := by
  have heq := Fintype.sum_equiv (finCongr (Nat.add_comm 1 n))
    (fun i : Fin (1 + n) ↦ f i)
    (fun i : Fin (n + 1) ↦ f ⟨i.1, by omega⟩) (fun _ ↦ rfl)
  rw [heq, Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext; dsimp only [Fin.succ]; omega

private lemma sum_fin_vertexCoeffs {R : Type*} [CommRing R] (G : EncodedEOGrid)
    {u : ℕ} (hu : u < G.2.2.length) (sign : ℤ) (x : Fin (1 + totalVars G) → R) :
    ∑ i : Fin (1 + totalVars G), ((lpVertexCoeffs G u sign).getD i.1 0 : R) * x i =
      (sign : R) * ((∑ k : Fin (G.2.2.getD u []).length,
        x ⟨1 + (varOffset G u + k.1), by have := varOffset_add_len_le hu; omega⟩) -
        x ⟨0, by omega⟩) := by
  rw [sum_fin_succ_eq]
  have h0 : (lpVertexCoeffs G u sign).getD 0 0 = -sign := rfl
  rw [h0]
  have hrest :
      ∑ j : Fin (totalVars G), ((lpVertexCoeffs G u sign).getD (1 + j.1) 0 : R) *
          x ⟨1 + j.1, by omega⟩ =
      (sign : R) * ∑ k : Fin (G.2.2.getD u []).length,
          x ⟨1 + (varOffset G u + k.1), by have := varOffset_add_len_le hu; omega⟩ := by
    have hget : ∀ j : Fin (totalVars G),
        (lpVertexCoeffs G u sign).getD (1 + j.1) 0 =
          if varOffset G u ≤ j.1 ∧ j.1 < varOffset G u + (G.2.2.getD u []).length
          then sign else 0 := fun j ↦ by
      simp only [lpVertexCoeffs, Nat.add_comm 1 j.1, List.getD_cons_succ]
      rw [list_getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_range]
      simp [Bool.and_eq_true]
    simp_rw [hget]
    rw [Finset.mul_sum]
    have hinj : ∀ k : Fin (G.2.2.getD u []).length, varOffset G u + k.1 < totalVars G := fun k ↦ by
      have := varOffset_add_len_le hu; omega
    let emb : Fin (G.2.2.getD u []).length ↪ Fin (totalVars G) :=
      ⟨fun k ↦ ⟨varOffset G u + k.1, hinj k⟩, fun a b h ↦ by
        simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
    have hemb : ∀ k, (emb k).1 = varOffset G u + k.1 := fun _ ↦ rfl
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hemb k]
      have hc : varOffset G u ≤ varOffset G u + k.1 ∧
          varOffset G u + k.1 < varOffset G u + (G.2.2.getD u []).length := by omega
      rw [ite_eq_left hc]
    · intro j _ hj
      have hnot : ¬(varOffset G u ≤ j.1 ∧ j.1 < varOffset G u + (G.2.2.getD u []).length) := by
        rintro ⟨hlo, hhi⟩
        apply hj
        rw [Finset.mem_map]
        refine ⟨⟨j.1 - varOffset G u, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; rw [hemb]; dsimp only; omega
      rw [ite_eq_right hnot]; simp
  rw [hrest]; push_cast; ring

private lemma sum_fin_edgeTerm {R : Type*} [CommRing R] (G : EncodedEOGrid)
    {u p : ℕ} (hu : u < G.2.2.length) (x : Fin (1 + totalVars G) → R) :
    ∑ j : Fin (totalVars G), (lpEdgeTerm G (u, p) j.1 : R) * x ⟨1 + j.1, by omega⟩ =
      ∑ k : Fin (G.2.2.getD u []).length,
        (if ((G.2.2.getD u []).getD k.1 ([], (0, 0))).1.getD p false then (1 : R) else 0) *
          x ⟨1 + (varOffset G u + k.1), by have := varOffset_add_len_le hu; omega⟩ := by
  have hinj : ∀ k : Fin (G.2.2.getD u []).length, varOffset G u + k.1 < totalVars G := fun k ↦ by
    have := varOffset_add_len_le hu; omega
  let emb : Fin (G.2.2.getD u []).length ↪ Fin (totalVars G) :=
    ⟨fun k ↦ ⟨varOffset G u + k.1, hinj k⟩, fun a b h ↦ by
      simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  have hemb : ∀ k, (emb k).1 = varOffset G u + k.1 := fun _ ↦ rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [lpEdgeTerm, hemb k]
    have hc1 : varOffset G u ≤ varOffset G u + k.1 := by omega
    have hc2 : varOffset G u + k.1 < varOffset G u + (G.2.2.getD u []).length := by omega
    simp only [hc1, hc2, decide_true, Bool.and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    cases ((G.2.2.getD u []).getD k.1 ([], (0, 0))).1.getD p false <;> simp
  · intro j _ hj
    have hnot : ¬(varOffset G u ≤ j.1 ∧ j.1 < varOffset G u + (G.2.2.getD u []).length) := by
      rintro ⟨hlo, hhi⟩
      apply hj
      rw [Finset.mem_map]
      refine ⟨⟨j.1 - varOffset G u, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; rw [hemb]; dsimp only; omega
    have hterm : lpEdgeTerm G (u, p) j.1 = 0 := by
      unfold lpEdgeTerm
      dsimp only
      exact ite_eq_right fun hc ↦ hnot (by simpa [Bool.and_eq_true] using hc)
    simp [hterm]

private lemma sum_fin_edgeCoeffs {R : Type*} [CommRing R] (G : EncodedEOGrid)
    {u₀ p₀ u₁ p₁ : ℕ} (hu₀ : u₀ < G.2.2.length) (hu₁ : u₁ < G.2.2.length) (sign : ℤ)
    (x : Fin (1 + totalVars G) → R) :
    ∑ i : Fin (1 + totalVars G), ((lpEdgeCoeffs G ((u₀, p₀), (u₁, p₁)) sign).getD i.1 0 : R) * x i =
      (sign : R) *
        ((∑ k : Fin (G.2.2.getD u₀ []).length,
            (if ((G.2.2.getD u₀ []).getD k.1 ([], (0, 0))).1.getD p₀ false then (1 : R) else 0) *
              x ⟨1 + (varOffset G u₀ + k.1), by have := varOffset_add_len_le hu₀; omega⟩) +
         (∑ k : Fin (G.2.2.getD u₁ []).length,
            (if ((G.2.2.getD u₁ []).getD k.1 ([], (0, 0))).1.getD p₁ false then (1 : R) else 0) *
              x ⟨1 + (varOffset G u₁ + k.1), by have := varOffset_add_len_le hu₁; omega⟩) -
         x ⟨0, by omega⟩) := by
  rw [sum_fin_succ_eq]
  have h0 : (lpEdgeCoeffs G ((u₀, p₀), (u₁, p₁)) sign).getD 0 0 = -sign := rfl
  rw [h0]
  have hrest :
      ∑ j : Fin (totalVars G),
          ((lpEdgeCoeffs G ((u₀, p₀), (u₁, p₁)) sign).getD (1 + j.1) 0 : R) *
            x ⟨1 + j.1, by omega⟩ =
      (sign : R) *
        ((∑ j : Fin (totalVars G), (lpEdgeTerm G (u₀, p₀) j.1 : R) * x ⟨1 + j.1, by omega⟩) +
         (∑ j : Fin (totalVars G), (lpEdgeTerm G (u₁, p₁) j.1 : R) * x ⟨1 + j.1, by omega⟩)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [lpEdgeCoeffs, Nat.add_comm 1 j.1, List.getD_cons_succ]
    rw [list_getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_range]
    push_cast; ring
  rw [hrest, sum_fin_edgeTerm G hu₀ x, sum_fin_edgeTerm G hu₁ x]
  push_cast; ring

private lemma supportFinset_equiv_fin {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω) (v : Fin n) :
    ∀ (f : (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ),
      ∑ α ∈ supportFinset (Ω.sig v), f α =
        ∑ k : Fin (G.2.2.getD v.1 []).length,
          f (finOfBits (2 * Ω.halfArity v) ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1) := by
  intro f
  set S := G.2.2.getD v.1 []
  have hnodup : (S.map Prod.fst).Nodup := hG.support_nodup v
  have hmem_supp : ∀ k : Fin S.length,
      finOfBits (2 * Ω.halfArity v) (S.getD k.1 ([], (0, 0))).1 ∈ supportFinset (Ω.sig v) := by
    intro k
    rw [mem_supportFinset, (hG.support_spec v _).1]
    have hget : S.getD k.1 ([], (0, 0)) = S[k.1] := list_getD_eq_getElem _ _ k.2
    rw [hget]
    have hwf := hG.support_wf v S[k.1] (List.getElem_mem k.2)
    refine ⟨S[k.1].2, ?_⟩
    rw [bitsOfFin_finOfBits hwf.1]
    exact List.getElem_mem k.2
  have hinj : ∀ k₁ k₂ : Fin S.length,
      finOfBits (2 * Ω.halfArity v) (S.getD k₁.1 ([], (0, 0))).1 =
      finOfBits (2 * Ω.halfArity v) (S.getD k₂.1 ([], (0, 0))).1 → k₁ = k₂ := by
    intro k₁ k₂ heq
    have h1 := list_getD_eq_getElem S ([], (0, 0)) k₁.2
    have h2 := list_getD_eq_getElem S ([], (0, 0)) k₂.2
    rw [h1, h2] at heq
    have hwf1 := hG.support_wf v S[k₁.1] (List.getElem_mem k₁.2)
    have hwf2 := hG.support_wf v S[k₂.1] (List.getElem_mem k₂.2)
    have hbits : S[k₁.1].1 = S[k₂.1].1 := by
      have := congrArg bitsOfFin heq
      rwa [bitsOfFin_finOfBits hwf1.1, bitsOfFin_finOfBits hwf2.1] at this
    have hmap : (S.map Prod.fst)[k₁.1]'(by simp [k₁.2]) =
      (S.map Prod.fst)[k₂.1]'(by simp [k₂.2]) := by
      simpa using hbits
    have hinj_fin := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨k₁.1, by simp [k₁.2]⟩) (a₂ := ⟨k₂.1, by simp [k₂.2]⟩) hmap
    have hval : (⟨k₁.1, by simp [k₁.2]⟩ : Fin (S.map Prod.fst).length).1 =
        (⟨k₂.1, by simp [k₂.2]⟩ : Fin (S.map Prod.fst).length).1 := congrArg Fin.val hinj_fin
    exact Fin.ext hval
  have hsurj : ∀ α ∈ supportFinset (Ω.sig v), ∃ k : Fin S.length,
      finOfBits (2 * Ω.halfArity v) (S.getD k.1 ([], (0, 0))).1 = α := by
    intro α hα
    obtain ⟨w, hw⟩ := (hG.support_spec v α).1.mp (mem_supportFinset.mp hα)
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hw
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [list_getD_eq_getElem _ _ hk, hget, finOfBits_bitsOfFin]
  symm
  exact Finset.sum_nbij
    (fun k : Fin S.length ↦ finOfBits (2 * Ω.halfArity v) (S.getD k.1 ([], (0, 0))).1)
    (fun k _ ↦ hmem_supp k)
    (fun k₁ _ k₂ _ h ↦ hinj k₁ k₂ h)
    (fun α hα ↦ by obtain ⟨k, hk⟩ := hsurj α hα; exact ⟨k, Finset.mem_univ k, hk⟩)
    (fun _ _ ↦ rfl)

private lemma lpFeasibility_build_real {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω)
    {lam : (v : Fin n) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam)
    (t : ℝ) (ht : 1 ≤ t) :
    let x : Fin (1 + totalVars G) → ℝ := fun i ↦
      if i.1 = 0 then t
      else
        match (List.range n).find? fun u ↦
            decide (varOffset G u ≤ i.1 - 1) &&
              decide (i.1 - 1 < varOffset G u + (G.2.2.getD u []).length) with
        | none => 0
        | some u =>
          if hu : u < n then
            let S := G.2.2.getD u []
            let k := i.1 - 1 - varOffset G u
            t * lam ⟨u, hu⟩ (finOfBits (2 * Ω.halfArity ⟨u, hu⟩) (S.getD k ([], (0, 0))).1)
          else 0
    (∀ (u : Fin n) (k : Fin (G.2.2.getD u.1 []).length),
      x ⟨1 + (varOffset G u.1 + k.1), by
        have := varOffset_add_len_le (by rw [hG.supports_length]; exact u.2); omega⟩ =
        t * lam u (finOfBits (2 * Ω.halfArity u) ((G.2.2.getD u.1 []).getD k.1 ([], (0, 0))).1)) ∧
    (∀ c ∈ lpFeasibilitySystem G,
      ∑ i : Fin (1 + totalVars G), (c.coeffs.getD i.1 0 : ℝ) * x i ≤ (c.bound : ℝ)) := by
  intro x
  have hval : ∀ (u : Fin n) (k : Fin (G.2.2.getD u.1 []).length),
      x ⟨1 + (varOffset G u.1 + k.1), by
        have := varOffset_add_len_le (by rw [hG.supports_length]; exact u.2); omega⟩ =
        t * lam u (finOfBits (2 * Ω.halfArity u) ((G.2.2.getD u.1 []).getD k.1 ([], (0,
          0))).1) := by
    intro u k
    have hidx : 1 + (varOffset G u.1 + k.1) ≠ 0 := by omega
    have hsub : 1 + (varOffset G u.1 + k.1) - 1 = varOffset G u.1 + k.1 := by omega
    have hfind : (List.range n).find? (fun u' ↦
        decide (varOffset G u' ≤ varOffset G u.1 + k.1) &&
          decide (varOffset G u.1 + k.1 < varOffset G u' + (G.2.2.getD u' []).length)) =
            some u.1 := by
      cases hf : (List.range n).find? (fun u' ↦
          decide (varOffset G u' ≤ varOffset G u.1 + k.1) &&
            decide (varOffset G u.1 + k.1 < varOffset G u' + (G.2.2.getD u' []).length)) with
      | none =>
        have hnone := List.find?_eq_none.mp hf u.1 (List.mem_range.mpr u.2)
        have hlt : k.1 < (G.2.2.getD u.1 []).length := k.2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnone
        exact absurd ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩ hnone
      | some u' =>
        have hu'mem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        have hinj := varIdx_inj (by rw [hG.supports_length]; exact hu'mem)
          (by rw [hG.supports_length]; exact u.2) (k₁ := varOffset G u.1 + k.1 - varOffset G u')
          (k₂ := k.1) (by omega) k.2 (by omega)
        rw [hinj.1]
    dsimp only [x]
    rw [ite_eq_right hidx, hsub, hfind]
    simp [u.2]
  refine ⟨hval, fun c hc ↦ ?_⟩
  simp only [lpFeasibilitySystem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap] at hc
  rcases hc with (((rfl | ⟨j, hj, rfl⟩) | ⟨u, hu, rfl | rfl⟩) | ⟨ep, hep, rfl | rfl⟩)
  · rw [sum_fin_unitRow (by omega)]
    have hx0 : x ⟨0, by omega⟩ = t := by simp [x]
    rw [hx0]; simp only [lpUnitRow]; push_cast; linarith
  · rw [List.mem_range] at hj
    rw [sum_fin_unitRow (by omega)]
    have hx_nonneg : 0 ≤ x ⟨1 + j, by omega⟩ := by
      dsimp only [x]; rw [ite_eq_right (by omega)]
      cases (List.range n).find? _ with
      | none => exact le_rfl
      | some u =>
        dsimp only
        split_ifs with hu
        · exact mul_nonneg (by linarith) (hlam.nonneg _ _)
        · exact le_rfl
    simp only [lpUnitRow]; push_cast; linarith
  · rw [List.mem_range, hG.numVertices] at hu
    rw [sum_fin_vertexCoeffs G (by rw [hG.supports_length]; exact hu)]
    have hx0 : x ⟨0, by omega⟩ = t := by simp [x]
    rw [hx0]
    have hsum : ∑ k : Fin (G.2.2.getD u []).length,
        x ⟨1 + (varOffset G u + k.1), by
          have := varOffset_add_len_le (by rw [hG.supports_length]; exact hu); omega⟩ =
        t * ∑ α ∈ supportFinset (Ω.sig ⟨u, hu⟩), lam ⟨u, hu⟩ α := by
      rw [supportFinset_equiv_fin hG ⟨u, hu⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hval ⟨u, hu⟩ k
    rw [hsum, hlam.vertex_sum ⟨u, hu⟩]; norm_num
  · rw [List.mem_range, hG.numVertices] at hu
    rw [sum_fin_vertexCoeffs G (by rw [hG.supports_length]; exact hu)]
    have hx0 : x ⟨0, by omega⟩ = t := by simp [x]
    rw [hx0]
    have hsum : ∑ k : Fin (G.2.2.getD u []).length,
        x ⟨1 + (varOffset G u + k.1), by
          have := varOffset_add_len_le (by rw [hG.supports_length]; exact hu); omega⟩ =
        t * ∑ α ∈ supportFinset (Ω.sig ⟨u, hu⟩), lam ⟨u, hu⟩ α := by
      rw [supportFinset_equiv_fin hG ⟨u, hu⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hval ⟨u, hu⟩ k
    rw [hsum, hlam.vertex_sum ⟨u, hu⟩]; norm_num
  · obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hep
    have heM : e < m := by rw [← hG.edgePorts_length]; exact he
    have hep_eq : G.2.1[e] =
        (((Ω.halfEdgeEquiv (⟨e, heM⟩, 0)).1.1, (Ω.halfEdgeEquiv (⟨e, heM⟩, 0)).2.1),
         ((Ω.halfEdgeEquiv (⟨e, heM⟩, 1)).1.1, (Ω.halfEdgeEquiv (⟨e, heM⟩, 1)).2.1)) := by
      have := hG.edgePort_eq ⟨e, heM⟩
      rwa [list_getD_eq_getElem _ _ he] at this
    rw [hep_eq]
    set h₀ := Ω.halfEdgeEquiv (⟨e, heM⟩, 0)
    set h₁ := Ω.halfEdgeEquiv (⟨e, heM⟩, 1)
    rw [sum_fin_edgeCoeffs G (by rw [hG.supports_length]; exact h₀.1.2)
      (by rw [hG.supports_length]; exact h₁.1.2)]
    have hx0 : x ⟨0, by omega⟩ = t := by simp [x]
    rw [hx0]
    have hside : ∀ (v : Fin n) (p : Fin (2 * Ω.halfArity v)),
        ∑ k : Fin (G.2.2.getD v.1 []).length,
          (if ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1.getD p.1 false then (1 : ℝ) else 0) *
            x ⟨1 + (varOffset G v.1 + k.1), by
              have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩ =
        t * ∑ α ∈ supportFinset (Ω.sig v), ((α p).val : ℝ) * lam v α := fun v p ↦ by
      rw [supportFinset_equiv_fin hG v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hval v k]
      simp only [finOfBits_apply]
      cases ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1.getD p.1 false <;>
        simp [show (1 : ZMod 2).val = 1 by decide]
    rw [hside h₀.1 h₀.2, hside h₁.1 h₁.2]
    have hedge := hlam.edge_sum ⟨e, heM⟩
    dsimp only at hedge
    have hsum1 : t * (∑ α ∈ supportFinset (Ω.sig h₀.1), ((α h₀.2).val : ℝ) * lam h₀.1 α) +
        t * (∑ α ∈ supportFinset (Ω.sig h₁.1), ((α h₁.2).val : ℝ) * lam h₁.1 α) = t := by
      rw [← mul_add, hedge, mul_one]
    push_cast; linarith
  · obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hep
    have heM : e < m := by rw [← hG.edgePorts_length]; exact he
    have hep_eq : G.2.1[e] =
        (((Ω.halfEdgeEquiv (⟨e, heM⟩, 0)).1.1, (Ω.halfEdgeEquiv (⟨e, heM⟩, 0)).2.1),
         ((Ω.halfEdgeEquiv (⟨e, heM⟩, 1)).1.1, (Ω.halfEdgeEquiv (⟨e, heM⟩, 1)).2.1)) := by
      have := hG.edgePort_eq ⟨e, heM⟩
      rwa [list_getD_eq_getElem _ _ he] at this
    rw [hep_eq]
    set h₀ := Ω.halfEdgeEquiv (⟨e, heM⟩, 0)
    set h₁ := Ω.halfEdgeEquiv (⟨e, heM⟩, 1)
    rw [sum_fin_edgeCoeffs G (by rw [hG.supports_length]; exact h₀.1.2)
      (by rw [hG.supports_length]; exact h₁.1.2)]
    have hx0 : x ⟨0, by omega⟩ = t := by simp [x]
    rw [hx0]
    have hside : ∀ (v : Fin n) (p : Fin (2 * Ω.halfArity v)),
        ∑ k : Fin (G.2.2.getD v.1 []).length,
          (if ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1.getD p.1 false then (1 : ℝ) else 0) *
            x ⟨1 + (varOffset G v.1 + k.1), by
              have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩ =
        t * ∑ α ∈ supportFinset (Ω.sig v), ((α p).val : ℝ) * lam v α := fun v p ↦ by
      rw [supportFinset_equiv_fin hG v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hval v k]
      simp only [finOfBits_apply]
      cases ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1.getD p.1 false <;>
        simp [show (1 : ZMod 2).val = 1 by decide]
    rw [hside h₀.1 h₀.2, hside h₁.1 h₁.2]
    have hedge := hlam.edge_sum ⟨e, heM⟩
    dsimp only at hedge
    have hsum1 : t * (∑ α ∈ supportFinset (Ω.sig h₀.1), ((α h₀.2).val : ℝ) * lam h₀.1 α) +
        t * (∑ α ∈ supportFinset (Ω.sig h₁.1), ((α h₁.2).val : ℝ) * lam h₁.1 α) = t := by
      rw [← mul_add, hedge, mul_one]
    push_cast; linarith

private lemma inPolytope_of_lpFeasibilitySystem_sol {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω)
    {x : Fin (1 + totalVars G) → ℚ}
    (hx : (LPFeasibility.matrix (lpFeasibilitySystem G) (1 + totalVars G)).map (Int.cast : ℤ → ℚ) *ᵥ
        x ≤ fun i ↦ (LPFeasibility.rhs (lpFeasibilitySystem G) i : ℚ)) :
    let lam : (v : Fin n) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ := fun v α ↦
      match (List.range (G.2.2.getD v.1 []).length).find? fun k ↦
          ((G.2.2.getD v.1 []).getD k ([], (0, 0))).1 == bitsOfFin α with
      | none => 0
      | some k =>
        if hk : k < (G.2.2.getD v.1 []).length then
          ((x ⟨1 + (varOffset G v.1 + k), by
            have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩ /
            x ⟨0, by omega⟩ : ℚ) : ℝ)
        else 0
    (1 ≤ x ⟨0, by omega⟩) ∧
    (∀ (v : Fin n) (k : Fin (G.2.2.getD v.1 []).length),
      lam v (finOfBits (2 * Ω.halfArity v) ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1) =
        ((x ⟨1 + (varOffset G v.1 + k.1), by
          have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩ /
          x ⟨0, by omega⟩ : ℚ) : ℝ)) ∧
    InPolytope Ω lam := by
  intro lam
  have hmem_le : ∀ c ∈ lpFeasibilitySystem G,
      ∑ i : Fin (1 + totalVars G), (c.coeffs.getD i.1 0 : ℚ) * x i ≤ (c.bound : ℚ) := by
    intro c hc
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    have hi := hx ⟨idx, hidx⟩
    simpa [mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using hi
  have hx0_ge : (1 : ℚ) ≤ x ⟨0, by omega⟩ := by
    have h := hmem_le (lpUnitRow (1 + totalVars G) 0 (-1) (-1)) (by simp [lpFeasibilitySystem])
    rw [sum_fin_unitRow (by omega)] at h
    simp only [lpUnitRow, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    exact neg_le_neg_iff.mp h
  have hx0_pos : (0 : ℚ) < x ⟨0, by omega⟩ := by linarith
  have hxj_nonneg : ∀ j : Fin (totalVars G), 0 ≤ x ⟨1 + j.1, by omega⟩ := fun j ↦ by
    have h := hmem_le (lpUnitRow (1 + totalVars G) (1 + j.1) (-1) 0) (by
      simp only [lpFeasibilitySystem, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨j.1, j.2, rfl⟩)))
    rw [sum_fin_unitRow (by omega)] at h
    simp only [lpUnitRow] at h; norm_num at h; linarith
  have hlam_at : ∀ (v : Fin n) (k : Fin (G.2.2.getD v.1 []).length),
      lam v (finOfBits (2 * Ω.halfArity v) ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1) =
        ((x ⟨1 + (varOffset G v.1 + k.1), by
          have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩ /
          x ⟨0, by omega⟩ : ℚ) : ℝ) := by
    intro v k
    have hwf := hG.support_wf v (G.2.2.getD v.1 [])[k.1] (List.getElem_mem k.2)
    have hbits : bitsOfFin (finOfBits (2 * Ω.halfArity v)
        ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1) =
        ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1 := by
      rw [list_getD_eq_getElem _ _ k.2, bitsOfFin_finOfBits hwf.1]
    have hfind : (List.range (G.2.2.getD v.1 []).length).find? (fun k' ↦
        ((G.2.2.getD v.1 []).getD k' ([], (0, 0))).1 ==
          ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1) = some k.1 := by
      cases hf : (List.range (G.2.2.getD v.1 []).length).find? (fun k' ↦
          ((G.2.2.getD v.1 []).getD k' ([], (0, 0))).1 ==
            ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1) with
      | none =>
        have hnone := List.find?_eq_none.mp hf k.1 (List.mem_range.mpr k.2)
        simp at hnone
      | some k' =>
        have hk' := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hpred := List.find?_some hf
        simp only [beq_iff_eq, list_getD_eq_getElem _ _ hk', list_getD_eq_getElem _ _ k.2] at hpred
        have hmap : ((G.2.2.getD v.1 []).map Prod.fst)[k']'(by rw [List.length_map]; exact hk') =
          ((G.2.2.getD v.1 []).map Prod.fst)[k.1]'(by rw [List.length_map]; exact k.2) := by
          simpa using hpred
        have hnd : ((G.2.2.getD v.1 []).map Prod.fst).Nodup := hG.support_nodup v
        have hinj_fin := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨k', by rw [List.length_map]; exact hk'⟩)
          (a₂ := ⟨k.1, by rw [List.length_map]; exact k.2⟩) hmap
        have hval : (⟨k', by rw [List.length_map]; exact hk'⟩ :
            Fin ((G.2.2.getD v.1 []).map Prod.fst).length).1 =
            (⟨k.1, by rw [List.length_map]; exact k.2⟩ :
            Fin ((G.2.2.getD v.1 []).map Prod.fst).length).1 := congrArg Fin.val hinj_fin
        exact congrArg some hval
    dsimp only [lam]
    rw [hbits, hfind]
    simp only [k.2, ↓reduceDIte]
  refine ⟨hx0_ge, hlam_at, ?_⟩
  refine
    { nonneg := fun v α ↦ by
        dsimp only [lam]
        cases (List.range (G.2.2.getD v.1 []).length).find? fun k ↦
            ((G.2.2.getD v.1 []).getD k ([], (0, 0))).1 == bitsOfFin α with
        | none => exact le_rfl
        | some k =>
          dsimp only
          split_ifs with hk
          · have hj := hxj_nonneg ⟨varOffset G v.1 + k, by
              have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩
            exact_mod_cast div_nonneg hj hx0_pos.le
          · exact le_rfl
      support_only := fun v α hα ↦ by
        dsimp only [lam]
        cases hf : (List.range (G.2.2.getD v.1 []).length).find? _ with
        | none => rfl
        | some k =>
          exfalso
          have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hpred := List.find?_some hf
          simp only [beq_iff_eq, list_getD_eq_getElem _ _ hk] at hpred
          apply hα
          rw [(hG.support_spec v α).1]
          refine ⟨(G.2.2.getD v.1 [])[k].2, ?_⟩
          rw [← hpred]
          exact List.getElem_mem hk
      vertex_sum := fun v ↦ by
        have h1 := hmem_le ⟨lpVertexCoeffs G v.1 1, 0⟩ (by
          simp only [lpFeasibilitySystem, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inl (Or.inr ⟨v.1, by rw [hG.numVertices]; exact v.2, Or.inl rfl⟩))
        have h2 := hmem_le ⟨lpVertexCoeffs G v.1 (-1), 0⟩ (by
          simp only [lpFeasibilitySystem, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inl (Or.inr ⟨v.1, by rw [hG.numVertices]; exact v.2, Or.inr rfl⟩))
        rw [sum_fin_vertexCoeffs G (by rw [hG.supports_length]; exact v.2)] at h1 h2
        have hsumQ : ∑ k : Fin (G.2.2.getD v.1 []).length,
            x ⟨1 + (varOffset G v.1 + k.1), by
              have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩ =
            x ⟨0, by omega⟩ := by dsimp only at h1 h2; push_cast at h1 h2; linarith
        rw [supportFinset_equiv_fin hG v]
        simp_rw [hlam_at v, Rat.cast_div]
        rw [← Finset.sum_div, ← Rat.cast_sum, hsumQ, div_self (by exact_mod_cast hx0_pos.ne')]
      edge_sum := fun e ↦ by
        dsimp only
        set h₀ := Ω.halfEdgeEquiv (e, 0)
        set h₁ := Ω.halfEdgeEquiv (e, 1)
        have hep_mem : (((h₀.1.1, h₀.2.1), (h₁.1.1, h₁.2.1)) : (ℕ × ℕ) × (ℕ × ℕ)) ∈ G.2.1 := by
          have := hG.edgePort_eq e
          rw [list_getD_eq_getElem _ _ (by rw [hG.edgePorts_length]; exact e.2)] at this
          rw [← this]; exact List.getElem_mem (by rw [hG.edgePorts_length]; exact e.2)
        have h1 := hmem_le ⟨lpEdgeCoeffs G ((h₀.1.1, h₀.2.1), (h₁.1.1, h₁.2.1)) 1, 0⟩ (by
          simp only [lpFeasibilitySystem, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false]
          exact Or.inr ⟨_, hep_mem, Or.inl rfl⟩)
        have h2 := hmem_le ⟨lpEdgeCoeffs G ((h₀.1.1, h₀.2.1), (h₁.1.1, h₁.2.1)) (-1), 0⟩ (by
          simp only [lpFeasibilitySystem, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false]
          exact Or.inr ⟨_, hep_mem, Or.inr rfl⟩)
        rw [sum_fin_edgeCoeffs G (by rw [hG.supports_length]; exact h₀.1.2)
          (by rw [hG.supports_length]; exact h₁.1.2)] at h1 h2
        have heqQ :
            (∑ k : Fin (G.2.2.getD h₀.1.1 []).length,
              (if ((G.2.2.getD h₀.1.1 []).getD k.1 ([], (0, 0))).1.getD h₀.2.1 false
                then (1 : ℚ) else 0) *
                x ⟨1 + (varOffset G h₀.1.1 + k.1), by
                  have := varOffset_add_len_le (by rw [hG.supports_length]; exact h₀.1.2); omega⟩) +
            (∑ k : Fin (G.2.2.getD h₁.1.1 []).length,
              (if ((G.2.2.getD h₁.1.1 []).getD k.1 ([], (0, 0))).1.getD h₁.2.1 false
                then (1 : ℚ) else 0) *
                x ⟨1 + (varOffset G h₁.1.1 + k.1), by
                  have := varOffset_add_len_le (by rw [hG.supports_length]; exact h₁.1.2); omega⟩) =
            x ⟨0, by omega⟩ := by dsimp only at h1 h2; push_cast at h1 h2; linarith
        have hside : ∀ (v : Fin n) (p : Fin (2 * Ω.halfArity v)),
            ∑ α ∈ supportFinset (Ω.sig v), ((α p).val : ℝ) * lam v α =
              ((∑ k : Fin (G.2.2.getD v.1 []).length,
                (if ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1.getD p.1 false
                  then (1 : ℚ) else 0) *
                  x ⟨1 + (varOffset G v.1 + k.1), by
                    have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩)
                      : ℚ) /
              (x ⟨0, by omega⟩ : ℝ) := fun v p ↦ by
          rw [supportFinset_equiv_fin hG v, Rat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hlam_at v k, Rat.cast_div]
          simp only [finOfBits_apply]
          cases ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1.getD p.1 false <;>
            simp [show (1 : ZMod 2).val = 1 by decide]
        rw [hside h₀.1 h₀.2, hside h₁.1 h₁.2, ← add_div, ← Rat.cast_add, heqQ,
          div_self (by exact_mod_cast hx0_pos.ne')] }

/-- Exact equivalence between the discrete LP feasibility query and `(polytope Ω).Nonempty`. -/
theorem lpFeasibilitySystem_mem_iff {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω) :
    lpFeasibilitySystem G ∈ LPFeasibility ↔ (polytope Ω).Nonempty := by
  constructor
  · intro hmem
    obtain ⟨x, hx⟩ :=
      (LPFeasibility.mem_iff_exists_mulVec_le (lpFeasibilitySystem_row_len G)).mp hmem
    obtain ⟨-, -, hlam⟩ := inPolytope_of_lpFeasibilitySystem_sol hG hx
    exact ⟨_, mem_polytope_iff.mpr hlam⟩
  · rintro ⟨lam, hlam⟩
    obtain ⟨-, h2⟩ := lpFeasibility_build_real hG (mem_polytope_iff.mp hlam) 1 le_rfl
    exact lpFeasibility_of_exists_real (lpFeasibilitySystem_row_len G) _ h2

/-- Exact equivalence between the discrete per-entry LP support query and
`α ∈ lpFeasibleSupport Ω v`. -/
theorem lpSupportQuery_mem_iff {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω)
    (v : Fin n) (k : Fin (G.2.2.getD v.1 []).length) :
    lpSupportQuery G v.1 k.1 ∈ LPFeasibility ↔
      finOfBits (2 * Ω.halfArity v) ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1 ∈
        lpFeasibleSupport Ω v := by
  set α := finOfBits (2 * Ω.halfArity v) ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1
  have hα_supp : α ∈ Function.support (Ω.sig v) := by
    rw [(hG.support_spec v α).1]
    have hwf := hG.support_wf v (G.2.2.getD v.1 [])[k.1] (List.getElem_mem k.2)
    refine ⟨(G.2.2.getD v.1 [])[k.1].2, ?_⟩
    rw [show bitsOfFin α = (G.2.2.getD v.1 [])[k.1].1 by
      simp only [α, list_getD_eq_getElem _ _ k.2]; exact bitsOfFin_finOfBits hwf.1]
    exact List.getElem_mem k.2
  have hrowQ : ∀ c ∈ lpSupportQuery G v.1 k.1, c.coeffs.length ≤ 1 + totalVars G := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp [lpUnitRow]
    · exact lpFeasibilitySystem_row_len G c hc'
  have hidx_lt : 1 + varOffset G v.1 + k.1 < 1 + totalVars G := by
    have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega
  constructor
  · intro hmem
    obtain ⟨x, hx⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hrowQ).mp hmem
    have hx_sys : (LPFeasibility.matrix (lpFeasibilitySystem G) (1 + totalVars G)).map
        (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (LPFeasibility.rhs (lpFeasibilitySystem G) i : ℚ) := by
      intro i
      have hi := hx ⟨i.1 + 1, by simp [lpSupportQuery]⟩
      dsimp only [mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, LPFeasibility.rhs,
        lpSupportQuery] at hi ⊢
      exact hi
    obtain ⟨hx0, hlam_at, hlam⟩ := inPolytope_of_lpFeasibilitySystem_sol hG hx_sys
    have h0 := hx ⟨0, by simp [lpSupportQuery]⟩
    have h0' : ∑ i : Fin (1 + totalVars G),
        ((lpUnitRow (1 + totalVars G) (1 + varOffset G v.1 + k.1) (-1) (-1)).coeffs.getD i.1 0 : ℚ)
          * x i ≤ (-1 : ℚ) := by
      dsimp only [mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, LPFeasibility.rhs,
        lpSupportQuery] at h0
      simpa [lpUnitRow] using h0
    rw [sum_fin_unitRow hidx_lt] at h0'
    have hxk_ge : (1 : ℚ) ≤ x ⟨1 + varOffset G v.1 + k.1, hidx_lt⟩ := by
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h0'
      exact neg_le_neg_iff.mp h0'
    rw [mem_lpFeasibleSupport_iff]
    refine ⟨hα_supp, _, hlam, ?_⟩
    have hvk := hlam_at v k
    dsimp only at hvk
    change 0 < (match (List.range (G.2.2.getD v.1 []).length).find? fun k' ↦
        ((G.2.2.getD v.1 []).getD k' ([], (0, 0))).1 == bitsOfFin α with
      | none => (0 : ℝ)
      | some k' =>
        if hk : k' < (G.2.2.getD v.1 []).length then
          ((x ⟨1 + (varOffset G v.1 + k'), by
            have := varOffset_add_len_le (by rw [hG.supports_length]; exact v.2); omega⟩ /
            x ⟨0, by omega⟩ : ℚ) : ℝ)
        else 0)
    rw [show bitsOfFin α = bitsOfFin (finOfBits (2 * Ω.halfArity v)
      ((G.2.2.getD v.1 []).getD k.1 ([], (0, 0))).1) from rfl, hvk]
    have hidx_eq : (⟨1 + (varOffset G v.1 + k.1), by omega⟩ : Fin (1 + totalVars G)) =
        ⟨1 + varOffset G v.1 + k.1, hidx_lt⟩ := Fin.ext (by dsimp; omega)
    have hpos : (0 : ℚ) < x ⟨1 + (varOffset G v.1 + k.1), by omega⟩ / x ⟨0, by omega⟩ := by
      rw [hidx_eq]
      exact div_pos (lt_of_lt_of_le zero_lt_one hxk_ge) (by linarith)
    exact_mod_cast hpos
  · intro hmem
    rw [mem_lpFeasibleSupport_iff] at hmem
    obtain ⟨-, lam, hlam, hpos⟩ := hmem
    set t : ℝ := max 1 (lam v α)⁻¹
    have ht1 : 1 ≤ t := le_max_left _ _
    obtain ⟨h1, h2⟩ := lpFeasibility_build_real hG hlam t ht1
    refine lpFeasibility_of_exists_real hrowQ (fun i ↦
      if i.1 = 0 then t
      else
        match (List.range n).find? fun u ↦
            decide (varOffset G u ≤ i.1 - 1) &&
              decide (i.1 - 1 < varOffset G u + (G.2.2.getD u []).length) with
        | none => 0
        | some u =>
          if hu : u < n then
            let S := G.2.2.getD u []
            let k := i.1 - 1 - varOffset G u
            t * lam ⟨u, hu⟩ (finOfBits (2 * Ω.halfArity ⟨u, hu⟩) (S.getD k ([], (0, 0))).1)
          else 0) fun c hc ↦ ?_
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [sum_fin_unitRow hidx_lt]
      have hvk := h1 v k
      have hmul : 1 ≤ t * lam v α := by
        calc (1 : ℝ) = (lam v α)⁻¹ * lam v α := (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ t * lam v α := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
      have hidx_eq : (⟨1 + varOffset G v.1 + k.1, hidx_lt⟩ : Fin (1 + totalVars G)) =
          ⟨1 + (varOffset G v.1 + k.1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx_eq]
      dsimp only at hvk ⊢
      change (↑(-1 : ℤ) : ℝ) * (if _ then t else _) ≤ _
      rw [show (if (⟨1 + (varOffset G v.1 + k.1), by omega⟩ : Fin (1 + totalVars G)).1 = 0 then t
          else
            match (List.range n).find? fun u ↦
                decide (varOffset G u ≤
                  (⟨1 + (varOffset G v.1 + k.1), by omega⟩ : Fin (1 + totalVars G)).1 - 1) &&
                  decide ((⟨1 + (varOffset G v.1 + k.1), by omega⟩ : Fin (1 + totalVars G)).1 - 1 <
                    varOffset G u + (G.2.2.getD u []).length) with
            | none => 0
            | some u =>
              if hu : u < n then
                let S := G.2.2.getD u []
                let k' := (⟨1 + (varOffset G v.1 + k.1), by omega⟩ : Fin (1 + totalVars G)).1 - 1 -
                  varOffset G u
                t * lam ⟨u, hu⟩ (finOfBits (2 * Ω.halfArity ⟨u, hu⟩) (S.getD k' ([], (0, 0))).1)
              else 0) = t * lam v α from hvk]
      simp only [lpUnitRow]; push_cast; linarith
    · exact h2 c hc'

/-! ### Part 5: Polynomial-time certificates for LP queries and pairing restriction -/

section PolyTimeGridOps

private lemma computableInPolyTime_listSumUnary :
    ComputableInPolyTime (fun l : List ℕ ↦ l.sum) (encList encUnary) encUnary := by
  have hsum_le : ∀ l : List ℕ, l.sum ≤ (encList encUnary l).length := fun l ↦ by
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [length_encList, List.map_cons, List.sum_cons, List.sum_cons]
      have ha : (encUnary a).length = a := by simp [encUnary_apply]
      rw [ha]
      have hrest : (encList encUnary rest).length =
          (rest.map fun x ↦ 2 * (encUnary x).length + 1).sum := length_encList encUnary rest
      omega
  have hfold := (foldlWith_spec
    (par := fun _ : List ℕ ↦ false) (list := fun l : List ℕ ↦ l) (init := fun _ : List ℕ ↦ 0)
    (step := fun (_ : Bool) (acc x : ℕ) ↦ acc + x)
    (const (encOut := encBool) false) id' (const 0)
    (unary_add' (fst _ _).snd' (snd _ _))
    (fun l consumed acc ↦ acc = consumed.sum)
    (fun _ ↦ rfl)
    (fun _ _ _ _ _ h ↦ by simp [h])
    (size := fun l ↦ (encList encUnary l).length)
    (encoding_length (encList encUnary)).polyBounded
    (fun l consumed acc hpref h ↦ by
      rw [h, show (encUnary consumed.sum).length = consumed.sum by simp [encUnary_apply]]
      exact Nat.le_trans (List.Sublist.sum_le_sum hpref.sublist (fun _ _ ↦ Nat.zero_le _))
        (hsum_le l))).1
  refine hfold.of_enc_eq fun l ↦ congrArg encUnary ?_
  have hgen : ∀ (a : ℕ) (xs : List ℕ), xs.foldl (· + ·) a = a + xs.sum := fun a xs ↦ by
    induction xs generalizing a with
    | nil => simp
    | cons b bs ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega
  simpa using (hgen 0 l).symm

theorem computableInPolyTime_varOffset :
    ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦ varOffset p.1 p.2)
      (encPair encEncodedEOGrid encUnary) encUnary := by
  unfold varOffset
  have htake := listTakeWithInput ((fst encEncodedEOGrid encUnary).snd'.snd') (snd _ _)
  have hmap : ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦
      (p.1.2.2.take p.2).map List.length) (encPair encEncodedEOGrid encUnary) (encList encUnary)
        := by
    apply mapWithInput htake
    exact (length_list (encPair encBits encGaussRat)).comp (snd _ _)
  exact computableInPolyTime_listSumUnary.comp hmap

theorem computableInPolyTime_totalVars :
    ComputableInPolyTime totalVars encEncodedEOGrid encUnary := by
  unfold totalVars
  have hmap : ComputableInPolyTime (fun G : EncodedEOGrid ↦ G.2.2.map List.length)
      encEncodedEOGrid (encList encUnary) := by
    apply mapWithInput (snd _ _).snd'
    exact (length_list (encPair encBits encGaussRat)).comp (snd _ _)
  exact computableInPolyTime_listSumUnary.comp hmap

private lemma computableInPolyTime_lpUnitRow :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℤ) × ℤ ↦
      lpUnitRow p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encIntBin) encIntBin) encLinearInequality := by
  have hcoeffs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℤ) × ℤ ↦
      (List.range p.1.1.1).map fun i ↦ if decide (i = p.1.1.2) then p.1.2 else 0)
      (encPair (encPair (encPair encUnary encUnary) encIntBin) encIntBin) (encList encIntBin) := by
    apply mapWithInput (range.comp ((fst _ _).fst'.fst'))
    have hp := fst (encPair (encPair (encPair encUnary encUnary) encIntBin) encIntBin) encUnary
    have hi := snd (encPair (encPair (encPair encUnary encUnary) encIntBin) encIntBin) encUnary
    exact (unary_eq' hi (hp.fst'.fst'.snd')).ite' (hp.fst'.snd') (const 0)
  have hmk : ComputableInPolyTime (fun p : List ℤ × ℤ ↦ (⟨p.1, p.2⟩ : LinearInequality))
      (encPair (encList encIntBin) encIntBin) encLinearInequality := by fun_prop
  exact (hmk.comp (hcoeffs.prod (snd _ _))).of_enc_eq fun p ↦
    congrArg encLinearInequality (by unfold lpUnitRow; rfl)

private lemma computableInPolyTime_lpVertexCoeffs :
    ComputableInPolyTime (fun p : (EncodedEOGrid × ℕ) × ℤ ↦ lpVertexCoeffs p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedEOGrid encUnary) encIntBin) (encList encIntBin) := by
  let encIn := encPair (encPair encEncodedEOGrid encUnary) encIntBin
  have hG := (fst (encPair encEncodedEOGrid encUnary) encIntBin).fst'
  have hu := (fst (encPair encEncodedEOGrid encUnary) encIntBin).snd'
  have hs := snd (encPair encEncodedEOGrid encUnary) encIntBin
  have hoff :=
    computableInPolyTime_varOffset.comp (fst (encPair encEncodedEOGrid encUnary) encIntBin)
  have hlen : ComputableInPolyTime (fun p : (EncodedEOGrid × ℕ) × ℤ ↦
      (p.1.1.2.2.getD p.1.2 []).length) encIn encUnary :=
    (length_list (encPair encBits encGaussRat)).comp (listGetDWithInput hG.snd'.snd' hu [])
  have hmap : ComputableInPolyTime (fun p : (EncodedEOGrid × ℕ) × ℤ ↦
      (List.range (totalVars p.1.1)).map fun j ↦
        if decide (varOffset p.1.1 p.1.2 ≤ j) &&
            decide (j < varOffset p.1.1 p.1.2 + (p.1.1.2.2.getD p.1.2 []).length)
        then p.2 else 0) encIn (encList encIntBin) := by
    apply mapWithInput (range.comp (computableInPolyTime_totalVars.comp hG))
    have hp := fst encIn encUnary
    have hj := snd encIn encUnary
    have hc1 := unary_le.comp ((hoff.comp hp).prod hj)
    have hc2 := unary_lt.comp (hj.prod (unary_add' (hoff.comp hp) (hlen.comp hp)))
    exact (bool_and' hc1 hc2).ite' (hs.comp hp) (const 0)
  have h := (ComputableInPolyTime.cons encIntBin).comp ((intBin_neg.comp hs).prod hmap)
  exact h.of_enc_eq fun p ↦ congrArg (encList encIntBin) (by unfold lpVertexCoeffs; rfl)

private lemma computableInPolyTime_lpEdgeTerm :
    ComputableInPolyTime (fun p : (EncodedEOGrid × (ℕ × ℕ)) × ℕ ↦ lpEdgeTerm p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedEOGrid (encPair encUnary encUnary)) encUnary) encIntBin := by
  let encIn := encPair (encPair encEncodedEOGrid (encPair encUnary encUnary)) encUnary
  have hG := (fst (encPair encEncodedEOGrid (encPair encUnary encUnary)) encUnary).fst'
  have hvp := (fst (encPair encEncodedEOGrid (encPair encUnary encUnary)) encUnary).snd'
  have hj := snd (encPair encEncodedEOGrid (encPair encUnary encUnary)) encUnary
  have hoff := computableInPolyTime_varOffset.comp (hG.prod hvp.fst')
  have hS := listGetDWithInput hG.snd'.snd' hvp.fst' []
  have hlen := (length_list (encPair encBits encGaussRat)).comp hS
  have hc1 := unary_le.comp (hoff.prod hj)
  have hc2 := unary_lt.comp (hj.prod (unary_add' hoff hlen))
  have hentry := listGetDWithInput hS (unary_sub.comp (hj.prod hoff)) ([], (0, 0))
  have hbit := bitsGetDWithInput hentry.fst' hvp.snd' false
  have hinner := hbit.ite' (const (encOut := encIntBin) 1) (const (encOut := encIntBin) 0)
  have h := (bool_and' hc1 hc2).ite' hinner (const (encOut := encIntBin) 0)
  exact h.of_enc_eq fun p ↦ congrArg encIntBin (by unfold lpEdgeTerm; rfl)

private lemma computableInPolyTime_lpEdgeCoeffs :
    ComputableInPolyTime (fun p : (EncodedEOGrid × ((ℕ × ℕ) × (ℕ × ℕ))) × ℤ ↦
      lpEdgeCoeffs p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedEOGrid encEdgePort) encIntBin) (encList encIntBin) := by
  let encIn := encPair (encPair encEncodedEOGrid encEdgePort) encIntBin
  have hG := (fst (encPair encEncodedEOGrid encEdgePort) encIntBin).fst'
  have hep := (fst (encPair encEncodedEOGrid encEdgePort) encIntBin).snd'
  have hs := snd (encPair encEncodedEOGrid encEdgePort) encIntBin
  have hmap : ComputableInPolyTime (fun p : (EncodedEOGrid × ((ℕ × ℕ) × (ℕ × ℕ))) × ℤ ↦
      (List.range (totalVars p.1.1)).map fun j ↦
        p.2 * (lpEdgeTerm p.1.1 p.1.2.1 j + lpEdgeTerm p.1.1 p.1.2.2 j))
      encIn (encList encIntBin) := by
    apply mapWithInput (range.comp (computableInPolyTime_totalVars.comp hG))
    have hp := fst encIn encUnary
    have hj := snd encIn encUnary
    have ht1 := computableInPolyTime_lpEdgeTerm.comp
      (((hG.comp hp).prod ((hep.comp hp).fst')).prod hj)
    have ht2 := computableInPolyTime_lpEdgeTerm.comp
      (((hG.comp hp).prod ((hep.comp hp).snd')).prod hj)
    exact intBin_mul' (hs.comp hp) (intBin_add' ht1 ht2)
  have h := (ComputableInPolyTime.cons encIntBin).comp ((intBin_neg.comp hs).prod hmap)
  exact h.of_enc_eq fun p ↦ congrArg (encList encIntBin) (by unfold lpEdgeCoeffs; rfl)

private lemma computableInPolyTime_lpFeas_p1 :
    ComputableInPolyTime (fun G : EncodedEOGrid ↦
      [lpUnitRow (1 + totalVars G) 0 (-1) (-1)]) encEncodedEOGrid LPFeasibility.encSystem := by
  have hdim := unary_add' (const (encOut := encUnary) 1) computableInPolyTime_totalVars
  have hrow := computableInPolyTime_lpUnitRow.comp
    (((hdim.prod (const (encOut := encUnary) 0)).prod
      (const (encOut := encIntBin) (-1))).prod (const (encOut := encIntBin) (-1)))
  have h := (ComputableInPolyTime.cons encLinearInequality).comp
    (hrow.prod (const (encOut := encList encLinearInequality) []))
  exact h.of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_lpFeas_p2 :
    ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range (totalVars G)).map fun j ↦ lpUnitRow (1 + totalVars G) (1 + j) (-1) 0)
      encEncodedEOGrid LPFeasibility.encSystem := by
  have hdim := unary_add' (const (encOut := encUnary) 1) computableInPolyTime_totalVars
  have h : ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range (totalVars G)).map fun j ↦ lpUnitRow (1 + totalVars G) (1 + j) (-1) 0)
      encEncodedEOGrid (encList encLinearInequality) := by
    apply mapWithInput (range.comp computableInPolyTime_totalVars)
    have hG := fst encEncodedEOGrid encUnary
    have hj := snd encEncodedEOGrid encUnary
    exact (computableInPolyTime_lpUnitRow.comp
      ((((hdim.comp hG).prod (unary_add' (const (encOut := encUnary) 1) hj)).prod
        (const (encOut := encIntBin) (-1))).prod (const (encOut := encIntBin) 0))).of_enc_eq
      fun _ ↦ rfl
  exact h.of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_lpFeas_p12 :
    ComputableInPolyTime (fun G : EncodedEOGrid ↦
      [lpUnitRow (1 + totalVars G) 0 (-1) (-1)] ++
        ((List.range (totalVars G)).map fun j ↦ lpUnitRow (1 + totalVars G) (1 + j) (-1) 0))
      encEncodedEOGrid LPFeasibility.encSystem :=
  ((listAppend encLinearInequality).comp
    (computableInPolyTime_lpFeas_p1.prod computableInPolyTime_lpFeas_p2)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_lpFeas_p3 :
    ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.1.1).flatMap fun u ↦ [⟨lpVertexCoeffs G u 1, 0⟩, ⟨lpVertexCoeffs G u (-1), 0⟩])
      encEncodedEOGrid LPFeasibility.encSystem := by
  have hmk : ComputableInPolyTime (fun p : List ℤ × ℤ ↦ (⟨p.1, p.2⟩ : LinearInequality))
      (encPair (encList encIntBin) encIntBin) encLinearInequality := by fun_prop
  have hpair : ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.1.1).map fun u ↦ [⟨lpVertexCoeffs G u 1, 0⟩, ⟨lpVertexCoeffs G u (-1), 0⟩])
      encEncodedEOGrid (encList LPFeasibility.encSystem) := by
    apply mapWithInput (range.comp (fst _ _).fst')
    have h1 := hmk.comp
      ((computableInPolyTime_lpVertexCoeffs.comp (id'.prod (const 1))).prod (const 0))
    have h2 := hmk.comp
      ((computableInPolyTime_lpVertexCoeffs.comp (id'.prod (const (-1)))).prod (const 0))
    exact (ComputableInPolyTime.cons encLinearInequality).comp
      (h1.prod ((ComputableInPolyTime.cons encLinearInequality).comp (h2.prod (const []))))
  exact ((flatten encLinearInequality).comp hpair).of_enc_eq fun G ↦ by simp [List.flatMap]

private lemma computableInPolyTime_lpFeas_p4 :
    ComputableInPolyTime (fun G : EncodedEOGrid ↦
      G.2.1.flatMap fun ep ↦ [⟨lpEdgeCoeffs G ep 1, 0⟩, ⟨lpEdgeCoeffs G ep (-1), 0⟩])
      encEncodedEOGrid LPFeasibility.encSystem := by
  have hmk : ComputableInPolyTime (fun p : List ℤ × ℤ ↦ (⟨p.1, p.2⟩ : LinearInequality))
      (encPair (encList encIntBin) encIntBin) encLinearInequality := by fun_prop
  have hpair : ComputableInPolyTime (fun G : EncodedEOGrid ↦
      G.2.1.map fun ep ↦ [⟨lpEdgeCoeffs G ep 1, 0⟩, ⟨lpEdgeCoeffs G ep (-1), 0⟩])
      encEncodedEOGrid (encList LPFeasibility.encSystem) := by
    apply mapWithInput (snd _ _).fst'
    have h1 := hmk.comp
      ((computableInPolyTime_lpEdgeCoeffs.comp (id'.prod (const 1))).prod (const 0))
    have h2 := hmk.comp
      ((computableInPolyTime_lpEdgeCoeffs.comp (id'.prod (const (-1)))).prod (const 0))
    exact (ComputableInPolyTime.cons encLinearInequality).comp
      (h1.prod ((ComputableInPolyTime.cons encLinearInequality).comp (h2.prod (const []))))
  exact ((flatten encLinearInequality).comp hpair).of_enc_eq fun G ↦ by simp [List.flatMap]

/-- Building the feasibility LP `lpFeasibilitySystem G` runs in polynomial time. -/
theorem computableInPolyTime_lpFeasibilitySystem :
    ComputableInPolyTime lpFeasibilitySystem encEncodedEOGrid LPFeasibility.encSystem := by
  have h123 := (listAppend encLinearInequality).comp
    (computableInPolyTime_lpFeas_p12.prod computableInPolyTime_lpFeas_p3)
  have h := (listAppend encLinearInequality).comp (h123.prod computableInPolyTime_lpFeas_p4)
  exact h.of_enc_eq fun G ↦ congrArg LPFeasibility.encSystem (by unfold lpFeasibilitySystem; rfl)

/-- Building the per-entry LP query `lpSupportQuery G v idx` runs in polynomial time. -/
theorem computableInPolyTime_lpSupportQuery :
    ComputableInPolyTime (fun p : (EncodedEOGrid × ℕ) × ℕ ↦ lpSupportQuery p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedEOGrid encUnary) encUnary) LPFeasibility.encSystem := by
  have hG := (fst (encPair encEncodedEOGrid encUnary) encUnary).fst'
  have hdim := unary_add' (const 1) (computableInPolyTime_totalVars.comp hG)
  have hidx := unary_add' (unary_add' (const 1)
    (computableInPolyTime_varOffset.comp (fst (encPair encEncodedEOGrid encUnary) encUnary)))
    (snd (encPair encEncodedEOGrid encUnary) encUnary)
  have hhead := computableInPolyTime_lpUnitRow.comp
    (((hdim.prod hidx).prod (const (-1))).prod (const (-1)))
  have h := (ComputableInPolyTime.cons encLinearInequality).comp
    (hhead.prod (computableInPolyTime_lpFeasibilitySystem.comp hG))
  exact h.of_enc_eq fun p ↦ congrArg LPFeasibility.encSystem (by unfold lpSupportQuery; rfl)

/-- Algorithm 1 lines 2–5 (`lpFilterSupports`) runs in polynomial time. -/
theorem computableInPolyTime_lpFilterSupports :
    ComputableInPolyTime lpFilterSupports encEncodedEOGrid (encList (encList encBits)) := by
  have h : ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.1.1).map fun v ↦
        let S := G.2.2.getD v []
        ((List.range S.length).filter fun idx ↦ khachiyanDecide (lpSupportQuery G v idx)).map
          fun idx ↦ (S.getD idx ([], (0, 0))).1) encEncodedEOGrid (encList (encList encBits)) := by
    apply mapWithInput (range.comp (fst _ _).fst')
    have hS := listGetDWithInput (fst encEncodedEOGrid encUnary).snd'.snd' (snd _ _) []
    have hrange := range.comp ((length_list (encPair encBits encGaussRat)).comp hS)
    have hfilt : ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦
        (List.range (p.1.2.2.getD p.2 []).length).filter fun idx ↦
          khachiyanDecide (lpSupportQuery p.1 p.2 idx))
        (encPair encEncodedEOGrid encUnary) (encList encUnary) :=
      filterWithInput hrange
        (computableInPolyTime_khachiyanDecide.comp computableInPolyTime_lpSupportQuery)
    apply mapWithInput hfilt
    exact (listGetDWithInput (hS.comp (fst _ _)) (snd _ _) ([], (0, 0))).fst'
  exact h.of_enc_eq fun G ↦ congrArg (encList (encList encBits)) (by unfold lpFilterSupports; rfl)


end PolyTimeGridOps

end Papers.arxiv_2607_27961
