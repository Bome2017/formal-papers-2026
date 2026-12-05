module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Mendes Araújo, Faustino Maciala, Pedro
   Patrício, "Drazin Inverses and Walk Structure of Oriented Dutch Windmill Graphs",
   arXiv:2603.15543v1, https://arxiv.org/abs/2603.15543v1, DOI:
   https://doi.org/10.1515/ms-2025-1060. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15543.WalkFragments

/-!
# Oriented Dutch Windmill Digraphs: Structural Walk Decomposition

This module establishes the center-decision extractor, uniqueness of the center-split normal form,
and structural walk decomposition in `Papers.arxiv_2603_15543.orientedDutchWindmill m n`,
formalizing the walk-decomposition machinery from Section 2 (`lines 400--504`) of C. Mendes
Araújo, Faustino Maciala, and Pedro Patrício, *Drazin inverses and walk structure of oriented Dutch
windmill graphs*, `arXiv:2603.15543v1`
(`Oriented_Duch_Windmill.tex`).

Specifically, every directed walk `p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v`
either avoids `Papers.arxiv_2603_15543.windmillCenter m n` (and is uniquely a forward intra-petal
segment `Papers.arxiv_2603_15543.petalSegmentWalk` of length at most `n - 2`), or visits
`Papers.arxiv_2603_15543.windmillCenter m n` (and admits a unique center-split decomposition
`Papers.arxiv_2603_15543.centerSplitWalk m n hn u v r`). We also deduce length-`pn - 1`
existence and counting characterizations via center-split decompositions.

## Main declarations

- **Injectivity of normal forms**:
  `Papers.arxiv_2603_15543.centerSplitWalk_injective`,
  `Papers.arxiv_2603_15543.windmillCycleChain_injective`,
  `Papers.arxiv_2603_15543.windmillCycleChain_injective_of_len`.
- **Center-avoiding and center-visiting walk decomposition**:
  `Papers.arxiv_2603_15543.exists_petalSegmentWalk_of_center_notMem`,
  `Papers.arxiv_2603_15543.length_le_sub_two_of_center_notMem`,
  `Papers.arxiv_2603_15543.arrowWalk_notMem_center_or_exists_centerSplitWalk`,
  `Papers.arxiv_2603_15543.exists_centerSplitWalk_of_center_mem`,
  `Papers.arxiv_2603_15543.existsUnique_centerSplitWalk_of_center_mem`.
- **Length `pn - 1` walk reduction and enumeration**:
  `Papers.arxiv_2603_15543.centerSplitWalk_length_eq_mul_sub_one_iff`,
  `Papers.arxiv_2603_15543.length_toCenter_add_fromCenter_eq_sub_one_iff`,
  `Papers.arxiv_2603_15543.exists_arrowWalk_mul_sub_one_iff_center_cond`,
  `Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_of_exists`,
  `Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_of_not_exists`.

## Source correspondence

- `Oriented_Duch_Windmill.tex` (`arXiv:2603.15543v1`):
  - Section 2 (`lines 400--452`, proofs of `\label{walksn-1}` and `\label{walksn-1a}`):
    dichotomy between center-avoiding walks
    (`Papers.arxiv_2603_15543.exists_petalSegmentWalk_of_center_notMem`,
    `Papers.arxiv_2603_15543.length_le_sub_two_of_center_notMem`) and center-visiting walks
    (`Papers.arxiv_2603_15543.arrowWalk_notMem_center_or_exists_centerSplitWalk`,
    `Papers.arxiv_2603_15543.existsUnique_centerSplitWalk_of_center_mem`), together with
    injectivity of `Papers.arxiv_2603_15543.centerSplitWalk`
    (`Papers.arxiv_2603_15543.centerSplitWalk_injective`).
  - Section 2 (`lines 453--504`, `\label{walks2n-1}` and `\label{walkspn-1}`): reduction of
    length `p * n - 1` walks to `p - 1` cycle choices and length `n - 1` center-bridging sums
    (`Papers.arxiv_2603_15543.centerSplitWalk_length_eq_mul_sub_one_iff`,
    `Papers.arxiv_2603_15543.length_toCenter_add_fromCenter_eq_sub_one_iff`,
    `Papers.arxiv_2603_15543.exists_arrowWalk_mul_sub_one_iff_center_cond`,
    `Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_of_exists`,
    `Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_of_not_exists`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_15543

open Digraph Finset Function

/-! ### Center-Decision Extractor and Structural Walk Decomposition -/

section WalkDecomposition

private def outgoingPetalOfArrow (m n : ℕ)
    (a : Σ x y, (orientedDutchWindmill m n).AdjHom x y) : Option (Fin m) :=
  if a.1 = windmillCenter m n then
    (windmillVertexEquiv m n a.2.1).map Prod.fst
  else none

private lemma outgoingPetalOfArrow_ne_center (m n : ℕ) {x y : Fin (m * (n - 1) + 1)}
    (hx : x ≠ windmillCenter m n) (e : (orientedDutchWindmill m n).AdjHom x y) :
    outgoingPetalOfArrow m n ⟨x, y, e⟩ = none := by
  simp [outgoingPetalOfArrow, hx]

private lemma filterMap_outgoingPetalOfArrow_eq_nil_of_center_notMem {m n : ℕ}
    {u v : Fin (m * (n - 1) + 1)}
    (p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v)
    (hp : windmillCenter m n ∉ p.vertices) :
    p.arrows.filterMap (outgoingPetalOfArrow m n) = [] := by
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨x, y, e⟩ he
  exact outgoingPetalOfArrow_ne_center m n
    (fun hxc ↦ hp (hxc ▸ TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p he)) e

private lemma filterMap_outgoingPetalOfArrow_petalToCenter (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    (j : Fin (n - 1)) :
    (petalToCenter m n hn k j).arrows.filterMap (outgoingPetalOfArrow m n) = [] := by
  rw [petalToCenter_def, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append,
    filterMap_outgoingPetalOfArrow_eq_nil_of_center_notMem _
      (windmillCenter_notMem_vertices_petalSegmentWalk _ _ _ _ _ _)]
  simp [outgoingPetalOfArrow]

private lemma filterMap_outgoingPetalOfArrow_toCenterWalk (m n : ℕ) (hn : 2 ≤ n)
    (u : Fin (m * (n - 1) + 1)) :
    (toCenterWalk m n hn u).arrows.filterMap (outgoingPetalOfArrow m n) = [] := by
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n u with rfl | ⟨k, j, rfl⟩
  · simp
  · simpa using filterMap_outgoingPetalOfArrow_petalToCenter m n hn k j

private lemma filterMap_outgoingPetalOfArrow_windmillCyclePrefix (m n : ℕ) (hn : 2 ≤ n)
    (k : Fin m) (d : ℕ) (hd : d < n - 1) :
    (windmillCyclePrefix m n hn k d hd).arrows.filterMap (outgoingPetalOfArrow m n) = [k] := by
  induction d with
  | zero =>
    rw [windmillCyclePrefix_zero, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
      List.nil_append, List.filterMap_cons, List.filterMap_nil]
    simp [outgoingPetalOfArrow, windmillVertexEquiv_apply_petalVertex]
  | succ d ih =>
    rw [windmillCyclePrefix_succ, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append,
      ih (Nat.lt_of_succ_lt hd), List.filterMap_cons, List.filterMap_nil,
      outgoingPetalOfArrow_ne_center m n (windmillPetalVertex_ne_center _ _ _ _) _]
    simp

private lemma filterMap_outgoingPetalOfArrow_windmillCycle (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (windmillCycle m n hn k).arrows.filterMap (outgoingPetalOfArrow m n) = [k] := by
  rw [windmillCycle_def, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append,
    filterMap_outgoingPetalOfArrow_windmillCyclePrefix m n hn k (n - 2) _,
    List.filterMap_cons, List.filterMap_nil,
    outgoingPetalOfArrow_ne_center m n (windmillPetalVertex_ne_center _ _ _ _) _]
  simp

private lemma filterMap_outgoingPetalOfArrow_windmillCycleChain (m n : ℕ) (hn : 2 ≤ n) :
    ∀ {s : ℕ} (r : Fin s → Fin m),
      (windmillCycleChain m n hn r).arrows.filterMap (outgoingPetalOfArrow m n) = List.ofFn r
  | 0, r => by simp [windmillCycleChain_zero, List.ofFn_zero]
  | s + 1, r => by
    rw [windmillCycleChain_succ, TauCeti.ArrowWalk.arrows_comp, List.filterMap_append,
      filterMap_outgoingPetalOfArrow_windmillCycleChain m n hn (fun i ↦ r i.castSucc),
      filterMap_outgoingPetalOfArrow_windmillCycle, List.ofFn_succ', List.concat_eq_append]

private lemma filterMap_outgoingPetalOfArrow_centerSplitWalk (m n : ℕ) (hn : 2 ≤ n)
    (u v : Fin (m * (n - 1) + 1)) {s : ℕ} (r : Fin s → Fin m) :
    (centerSplitWalk m n hn u v r).arrows.filterMap (outgoingPetalOfArrow m n) =
      List.ofFn r ++ (fromCenterWalk m n hn v).arrows.filterMap (outgoingPetalOfArrow m n) := by
  rw [centerSplitWalk_def, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp,
    List.filterMap_append, List.filterMap_append,
    filterMap_outgoingPetalOfArrow_toCenterWalk, List.nil_append,
    filterMap_outgoingPetalOfArrow_windmillCycleChain]

/-- `Papers.arxiv_2603_15543.centerSplitWalk m n hn u v` is injective on
`Σ s : ℕ, Fin s → Fin m`. -/
theorem centerSplitWalk_injective (m n : ℕ) (hn : 2 ≤ n) (u v : Fin (m * (n - 1) + 1)) :
    Injective (fun sr : Σ s : ℕ, Fin s → Fin m ↦ centerSplitWalk m n hn u v sr.2) := by
  rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h
  have hfm := congrArg
    (fun q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v ↦
      q.arrows.filterMap (outgoingPetalOfArrow m n)) h
  rw [filterMap_outgoingPetalOfArrow_centerSplitWalk,
    filterMap_outgoingPetalOfArrow_centerSplitWalk] at hfm
  have hofFn : List.ofFn r₁ = List.ofFn r₂ := List.append_cancel_right hfm
  have hs : s₁ = s₂ := by
    have hl := congrArg List.length hofFn
    simpa [List.length_ofFn] using hl
  subst hs
  exact congrArg (Sigma.mk s₁) (List.ofFn_injective hofFn)

/-- `Papers.arxiv_2603_15543.windmillCycleChain m n hn` is injective on
`Σ s : ℕ, Fin s → Fin m`. -/
theorem windmillCycleChain_injective (m n : ℕ) (hn : 2 ≤ n) :
    Injective (fun sr : Σ s : ℕ, Fin s → Fin m ↦ windmillCycleChain m n hn sr.2) := by
  rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h
  apply centerSplitWalk_injective m n hn (windmillCenter m n) (windmillCenter m n)
  simpa [centerSplitWalk_def] using h

/-- `Papers.arxiv_2603_15543.windmillCycleChain m n hn` at fixed length `s` is injective on
`Fin s → Fin m`. -/
theorem windmillCycleChain_injective_of_len (m n : ℕ) (hn : 2 ≤ n) (s : ℕ) :
    Injective (windmillCycleChain m n hn (s := s)) := by
  intro r₁ r₂ h
  have hs := windmillCycleChain_injective m n hn (a₁ := ⟨s, r₁⟩) (a₂ := ⟨s, r₂⟩) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2

/-- Every walk avoiding `Papers.arxiv_2603_15543.windmillCenter m n` lies on a single petal as a
`Papers.arxiv_2603_15543.petalSegmentWalk`. -/
theorem exists_petalSegmentWalk_of_center_notMem {m n : ℕ} {u v : Fin (m * (n - 1) + 1)}
    (p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v)
    (hp : windmillCenter m n ∉ p.vertices) :
    ∃ (k : Fin m) (j₁ j₂ : Fin (n - 1)) (h : j₁.1 ≤ j₂.1),
      u = windmillPetalVertex m n k j₁ ∧ v = windmillPetalVertex m n k j₂ ∧
        p.vertices = (petalSegmentWalk m n k j₁ j₂ h).vertices := by
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hp
    rcases eq_windmillCenter_or_exists_windmillPetalVertex m n u with rfl | ⟨k, j, rfl⟩
    · exact absurd rfl hp
    · exact ⟨k, j, j, le_rfl, rfl, rfl, by simp⟩
  | @cons w v p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton, not_or] at hp
    obtain ⟨k, j₁, j', h', hu, rfl, hverts⟩ := ih hp.1
    have hadj : (orientedDutchWindmill m n).Adj (windmillPetalVertex m n k j') v := e.down
    rw [orientedDutchWindmill_adj_petalVertex_left_iff] at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · exact absurd rfl hp.2
    · have h12 : j₁.1 ≤ j₂.1 := by omega
      refine ⟨k, j₁, j₂, h12, hu, rfl, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, hverts,
        petalSegmentWalk_succ h' hj₂ h12, TauCeti.ArrowWalk.vertices_cons]

/-- Any walk avoiding `Papers.arxiv_2603_15543.windmillCenter m n` has length at most `n - 2`. -/
theorem length_le_sub_two_of_center_notMem {m n : ℕ} {u v : Fin (m * (n - 1) + 1)}
    (p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v)
    (hp : windmillCenter m n ∉ p.vertices) :
    p.length ≤ n - 2 := by
  obtain ⟨k, j₁, j₂, h, _, _, hverts⟩ := exists_petalSegmentWalk_of_center_notMem p hp
  have hlen : p.length + 1 = (j₂.1 - j₁.1) + 1 := by
    simpa only [Quiver.Path.vertices_length, length_petalSegmentWalk] using
      congrArg List.length hverts
  rw [Nat.succ.inj hlen]; have := j₂.isLt; omega

/-- Every walk from `u` to `v` in `Papers.arxiv_2603_15543.orientedDutchWindmill m n` (`2 ≤ n`)
either avoids `Papers.arxiv_2603_15543.windmillCenter m n` or is
`Papers.arxiv_2603_15543.centerSplitWalk m n hn u v r` for some cycle list
`r : Fin s → Fin m`. -/
theorem arrowWalk_notMem_center_or_exists_centerSplitWalk {m n : ℕ} (hn : 2 ≤ n)
    {u v : Fin (m * (n - 1) + 1)}
    (p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v) :
    windmillCenter m n ∉ p.vertices ∨
      ∃ (s : ℕ) (r : Fin s → Fin m), p = centerSplitWalk m n hn u v r := by
  induction p with
  | nil =>
    rcases eq_windmillCenter_or_exists_windmillPetalVertex m n u with rfl | ⟨k, j, rfl⟩
    · exact Or.inr ⟨0, Fin.elim0, by simp [centerSplitWalk_def, windmillCycleChain_zero]⟩
    · exact Or.inl (by simp)
  | @cons w v p e ih =>
    rcases ih with hp_not | ⟨s, r, rfl⟩
    · obtain ⟨k, j₁, j', h', hu, rfl, hverts⟩ := exists_petalSegmentWalk_of_center_notMem p hp_not
      have hadj : (orientedDutchWindmill m n).Adj (windmillPetalVertex m n k j') v := e.down
      rw [orientedDutchWindmill_adj_petalVertex_left_iff] at hadj
      rcases hadj with ⟨hj', rfl⟩ | ⟨j₂, hj₂, rfl⟩
      · right; subst hu; refine ⟨0, Fin.elim0, TauCeti.ArrowWalk.vertices_injective ?_⟩
        have hj'_lt := j'.isLt
        have hn2 : n - 2 < n - 1 := by omega
        have hj'eq : j' = ⟨n - 2, hn2⟩ := Fin.ext (by dsimp only; omega)
        subst hj'eq
        rw [centerSplitWalk_def, toCenterWalk_petalVertex, windmillCycleChain_zero,
          fromCenterWalk_center, TauCeti.ArrowWalk.vertices_cons]
        simp only [Quiver.Path.comp_nil]
        rw [petalToCenter_def, TauCeti.ArrowWalk.vertices_cons, hverts]
      · left
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton, not_or]
        exact ⟨hp_not, center_ne_windmillPetalVertex m n k j₂⟩
    · right
      rcases eq_windmillCenter_or_exists_windmillPetalVertex m n w with rfl | ⟨k₂, j', rfl⟩
      · obtain ⟨hn', k₂, rfl⟩ := orientedDutchWindmill_adj_center_left_iff.mp e.down
        refine ⟨s, r, TauCeti.ArrowWalk.vertices_injective ?_⟩
        have hfrom : (fromCenterWalk m n hn (petalStart m n hn' k₂)).vertices =
            [windmillCenter m n, petalStart m n hn' k₂] := by
          rw [petalStart_def, fromCenterWalk_petalVertex, windmillCyclePrefix_zero,
            TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; rfl
        have hend := @Quiver.Path.dropLast_append_end_eq _ ⟨(orientedDutchWindmill m n).AdjHom⟩
          _ _ ((toCenterWalk m n hn u).comp (windmillCycleChain m n hn r))
        rw [centerSplitWalk_def, fromCenterWalk_center, centerSplitWalk_def]
        simp only [Quiver.Path.comp_nil, Quiver.Path.vertices_cons]
        conv_rhs => rw [TauCeti.ArrowWalk.vertices_comp]
        rw [hfrom, show [windmillCenter m n, petalStart m n hn' k₂] =
            [windmillCenter m n] ++ [petalStart m n hn' k₂] from rfl,
          ← List.append_assoc, hend, List.concat_eq_append]
      · have hadj : (orientedDutchWindmill m n).Adj (windmillPetalVertex m n k₂ j') v := e.down
        rw [orientedDutchWindmill_adj_petalVertex_left_iff] at hadj
        rcases hadj with ⟨hj', rfl⟩ | ⟨j₂, hj₂, rfl⟩
        · refine ⟨s + 1, Fin.snoc r k₂, TauCeti.ArrowWalk.vertices_injective ?_⟩
          have hj'_lt := j'.isLt
          have hn2 : n - 2 < n - 1 := by omega
          have hj'eq : j' = ⟨n - 2, hn2⟩ := Fin.ext (by dsimp only; omega)
          subst hj'eq
          rw [centerSplitWalk_def, fromCenterWalk_petalVertex,
            centerSplitWalk_def, windmillCycleChain_snoc, fromCenterWalk_center]
          simp only [Quiver.Path.comp_nil, ← Quiver.Path.comp_cons, ← Quiver.Path.comp_assoc]
          have hcyc : ((windmillCyclePrefix m n hn k₂ (n - 2) hn2).cons e).vertices =
              (windmillCycle m n hn k₂).vertices := by
            rw [windmillCycle_def, TauCeti.ArrowWalk.vertices_cons,
              TauCeti.ArrowWalk.vertices_cons]
          simp only [Quiver.Path.vertices_comp, hcyc]
        · refine ⟨s, r, TauCeti.ArrowWalk.vertices_injective ?_⟩
          have hpref : ∀ d (hd : d < n - 1), d = j'.1 + 1 →
              ((windmillCyclePrefix m n hn k₂ j'.1 j'.isLt).cons e).vertices =
                (windmillCyclePrefix m n hn k₂ d hd).vertices := by
            intro d hd hd_eq; subst hd_eq
            rw [windmillCyclePrefix_succ, TauCeti.ArrowWalk.vertices_cons,
              TauCeti.ArrowWalk.vertices_cons]
            have hvt : windmillPetalVertex m n k₂ ⟨j'.1 + 1, hd⟩ =
                windmillPetalVertex m n k₂ j₂ :=
              congrArg (windmillPetalVertex m n k₂) (Fin.ext hj₂.symm)
            rw [hvt]
          rw [centerSplitWalk_def, fromCenterWalk_petalVertex, centerSplitWalk_def,
            fromCenterWalk_petalVertex]
          change (((((toCenterWalk m n hn u).comp (windmillCycleChain m n hn r)).comp
              (windmillCyclePrefix m n hn k₂ j'.1 j'.isLt)).cons e)).vertices = _
          simp only [← Quiver.Path.comp_cons, Quiver.Path.vertices_comp, hpref j₂.1 j₂.isLt hj₂]

/-- Every walk visiting `Papers.arxiv_2603_15543.windmillCenter m n` equals
`Papers.arxiv_2603_15543.centerSplitWalk m n hn u v r` for some `s : ℕ` and
`r : Fin s → Fin m`. -/
theorem exists_centerSplitWalk_of_center_mem {m n : ℕ} (hn : 2 ≤ n)
    {u v : Fin (m * (n - 1) + 1)}
    (p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v)
    (hp : windmillCenter m n ∈ p.vertices) :
    ∃ (s : ℕ) (r : Fin s → Fin m), p = centerSplitWalk m n hn u v r :=
  (arrowWalk_notMem_center_or_exists_centerSplitWalk hn p).resolve_left (not_not.mpr hp)

/-- Every walk visiting `Papers.arxiv_2603_15543.windmillCenter m n` admits a unique
decomposition `Papers.arxiv_2603_15543.centerSplitWalk m n hn u v sr.2`. -/
theorem existsUnique_centerSplitWalk_of_center_mem {m n : ℕ} (hn : 2 ≤ n)
    {u v : Fin (m * (n - 1) + 1)}
    (p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v)
    (hp : windmillCenter m n ∈ p.vertices) :
    ∃! sr : Σ s : ℕ, Fin s → Fin m, p = centerSplitWalk m n hn u v sr.2 := by
  obtain ⟨s, r, hr⟩ := exists_centerSplitWalk_of_center_mem hn p hp
  exact ⟨⟨s, r⟩, hr, fun sr' h' ↦ (centerSplitWalk_injective m n hn u v (hr.symm.trans h')).symm⟩

/-- For `1 ≤ p`, the center-split walk length `(toCenterWalk m n hn u).length + s * n +
(fromCenterWalk m n hn v).length` equals `p * n - 1` if and only if `s = p - 1` and
`(toCenterWalk m n hn u).length + (fromCenterWalk m n hn v).length = n - 1`. -/
theorem centerSplitWalk_length_eq_mul_sub_one_iff {m n p s : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (u v : Fin (m * (n - 1) + 1)) :
    (toCenterWalk m n hn u).length + s * n + (fromCenterWalk m n hn v).length = p * n - 1 ↔
      s = p - 1 ∧ (toCenterWalk m n hn u).length + (fromCenterWalk m n hn v).length = n - 1 := by
  set a := (toCenterWalk m n hn u).length
  set b := (fromCenterWalk m n hn v).length
  have ha : a ≤ n - 1 := length_toCenterWalk_le m n hn u
  have hb : b ≤ n - 1 := length_fromCenterWalk_le m n hn v
  have hp1 : (p - 1) * n + n = p * n := by
    calc (p - 1) * n + n = (p - 1 + 1) * n := by rw [Nat.add_one_mul]
      _ = p * n := by congr 1; omega
  have hpn_pos : 1 ≤ p * n := by nlinarith
  constructor
  · intro h
    have hsp : s < p := by
      by_contra hge
      have := Nat.mul_le_mul_right n (Nat.le_of_not_lt hge); omega
    have hs_ge : p - 1 ≤ s := by
      by_contra hlt
      have hmul := Nat.mul_le_mul_right n (show s + 2 ≤ p by omega)
      have hs2 : (s + 2) * n = s * n + 2 * n := by ring
      omega
    have hs_eq : s = p - 1 := by omega
    refine ⟨hs_eq, ?_⟩; rw [hs_eq] at h; omega
  · rintro ⟨rfl, hab⟩; omega

/-- Characterization of vertex pairs `(i, j)` whose shortest center-bridging walk length
`(toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length` equals `n - 1`. -/
theorem length_toCenter_add_fromCenter_eq_sub_one_iff {m n : ℕ} (hn : 2 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    (toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length = n - 1 ↔
      (i = windmillCenter m n ∧ ∃ k : Fin m, j = petalEnd m n hn k) ∨
        (j = windmillCenter m n ∧ ∃ k : Fin m, i = petalStart m n hn k) ∨
        (∃ (k r : Fin m) (j₁ j₂ : Fin (n - 1)),
          i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
            j₁.1 = j₂.1 + 1) := by
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n i with rfl | ⟨k, j₁, rfl⟩ <;>
    rcases eq_windmillCenter_or_exists_windmillPetalVertex m n j with rfl | ⟨r, j₂, rfl⟩
  · simp only [length_toCenterWalk_center, length_fromCenterWalk_center, add_zero]
    refine ⟨fun h ↦ by omega, ?_⟩
    rintro (⟨_, k, hk⟩ | ⟨_, k, hk⟩ | ⟨k, _, j₁, _, h, _⟩)
    · exact absurd hk (center_ne_petalEnd m n hn k)
    · exact absurd hk (center_ne_petalStart m n hn k)
    · exact absurd h (center_ne_windmillPetalVertex m n k j₁)
  · simp only [length_toCenterWalk_center, length_fromCenterWalk_petalVertex, zero_add,
      true_and, petalEnd_def]
    refine ⟨fun hj ↦ Or.inl
      ⟨r, congrArg (windmillPetalVertex m n r) (Fin.ext (by dsimp only; omega))⟩, ?_⟩
    rintro (⟨r', hr'⟩ | ⟨h0, _⟩ | ⟨k', _, j₁, _, h0, _⟩)
    · obtain ⟨_, hj⟩ := windmillPetalVertex_inj.mp hr'
      have := congrArg Fin.val hj; dsimp only at this; omega
    · exact absurd h0 (windmillPetalVertex_ne_center m n r j₂)
    · exact absurd h0 (center_ne_windmillPetalVertex m n k' j₁)
  · simp only [length_toCenterWalk_petalVertex, length_fromCenterWalk_center, add_zero,
      true_and, petalStart_def]
    refine ⟨fun hj ↦ by have hj1 := j₁.isLt; exact Or.inr (Or.inl
      ⟨k, congrArg (windmillPetalVertex m n k) (Fin.ext (by dsimp only; omega))⟩), ?_⟩
    rintro (⟨h0, _⟩ | ⟨k', hk'⟩ | ⟨_, r', _, j₂, _, h0, _⟩)
    · exact absurd h0 (windmillPetalVertex_ne_center m n k j₁)
    · obtain ⟨_, hj⟩ := windmillPetalVertex_inj.mp hk'
      have := congrArg Fin.val hj; dsimp only at this; omega
    · exact absurd h0 (center_ne_windmillPetalVertex m n r' j₂)
  · simp only [length_toCenterWalk_petalVertex, length_fromCenterWalk_petalVertex]
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    refine ⟨fun _ ↦ Or.inr (Or.inr ⟨k, r, j₁, j₂, rfl, rfl, by omega⟩), ?_⟩
    rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨k', r', j₁', j₂', hi, hj, hstep⟩)
    · exact absurd h0 (windmillPetalVertex_ne_center m n k j₁)
    · exact absurd h0 (windmillPetalVertex_ne_center m n r j₂)
    · obtain ⟨_, hj1eq⟩ := windmillPetalVertex_inj.mp hi
      obtain ⟨_, hj2eq⟩ := windmillPetalVertex_inj.mp hj
      rw [← hj1eq, ← hj2eq] at hstep; omega

private lemma windmillCenter_mem_of_length_mul_sub_one {m n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {i j : Fin (m * (n - 1) + 1)}
    (q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j) (hq : q.length = p * n - 1) :
    windmillCenter m n ∈ q.vertices := by
  by_contra hnot
  have hle := length_le_sub_two_of_center_notMem q hnot
  have hn_le : n ≤ p * n := Nat.le_mul_of_pos_left n hp
  omega

private noncomputable def arrowWalkMulSubOneEquiv {m n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {i j : Fin (m * (n - 1) + 1)}
    (h : (toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length = n - 1) :
    (Fin (p - 1) → Fin m) ≃
      {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = p * n - 1} :=
  Equiv.ofBijective
    (fun r ↦ ⟨centerSplitWalk m n hn i j r, by
      rw [length_centerSplitWalk, centerSplitWalk_length_eq_mul_sub_one_iff hn hp i j]
      exact ⟨rfl, h⟩⟩)
    ⟨fun r₁ r₂ heq ↦ by
      have hs := centerSplitWalk_injective m n hn i j (a₁ := ⟨p - 1, r₁⟩) (a₂ := ⟨p - 1, r₂⟩)
        (congrArg Subtype.val heq)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2,
     fun ⟨q, hq⟩ ↦ by
      obtain ⟨s, r, rfl⟩ := exists_centerSplitWalk_of_center_mem hn q
        (windmillCenter_mem_of_length_mul_sub_one hn hp q hq)
      rw [length_centerSplitWalk, centerSplitWalk_length_eq_mul_sub_one_iff hn hp i j] at hq
      obtain ⟨rfl, _⟩ := hq; exact ⟨r, rfl⟩⟩

/-- For `2 ≤ n` and `1 ≤ p`, there exists a directed walk of length `p * n - 1` from `i` to `j`
if and only if `(toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length = n - 1`. -/
theorem exists_arrowWalk_mul_sub_one_iff_center_cond {m n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (i j : Fin (m * (n - 1) + 1)) :
    (∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = p * n - 1) ↔
      (toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length = n - 1 := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨s, r, rfl⟩ := exists_centerSplitWalk_of_center_mem hn q
      (windmillCenter_mem_of_length_mul_sub_one hn hp q hq)
    rw [length_centerSplitWalk, centerSplitWalk_length_eq_mul_sub_one_iff hn hp i j] at hq
    exact hq.2
  · intro h
    have hk : Nonempty (Fin m) := by
      rw [length_toCenter_add_fromCenter_eq_sub_one_iff] at h
      rcases h with ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨k, _⟩ <;> exact ⟨k⟩
    obtain ⟨k₀⟩ := hk
    exact ⟨(arrowWalkMulSubOneEquiv hn hp h (fun _ ↦ k₀)).1,
      (arrowWalkMulSubOneEquiv hn hp h (fun _ ↦ k₀)).2⟩

/-- When `(toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length = n - 1` (`2 ≤ n`,
`1 ≤ p`), the number of directed walks of length `p * n - 1` from `i` to `j` is `m ^ (p - 1)`. -/
theorem card_arrowWalk_mul_sub_one_of_exists {m n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {i j : Fin (m * (n - 1) + 1)}
    (h : (toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length = n - 1) :
    Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = p * n - 1} =
      m ^ (p - 1) := by
  rw [← Fintype.card_congr (arrowWalkMulSubOneEquiv hn hp h), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- When `(toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length ≠ n - 1` (`2 ≤ n`,
`1 ≤ p`), there are `0` directed walks of length `p * n - 1` from `i` to `j`. -/
theorem card_arrowWalk_mul_sub_one_of_not_exists {m n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {i j : Fin (m * (n - 1) + 1)}
    (h : ¬ ((toCenterWalk m n hn i).length + (fromCenterWalk m n hn j).length = n - 1)) :
    Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = p * n - 1} =
      0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ h ((exists_arrowWalk_mul_sub_one_iff_center_cond hn hp i j).mp ⟨q, hq⟩)⟩

end WalkDecomposition

end Papers.arxiv_2603_15543
