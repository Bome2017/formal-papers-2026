module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.TiCHardnessHost
import Mathlib.Tactic.Linarith

/-!
# Concrete Stride-Encoded Graphs for Tree-in-Caterpillar Hardness

This module defines the polynomial-size concrete `Graph` encodings `ticTreeGraph` and
`ticHostGraph` realizing `ticTree` and `ticFixedHostLayout`, together with their explicit graph
isomorphisms `ticTree_iso_ticTreeGraph` and `ticFixedHost_iso_ticHostGraph`.

## Main definitions

* `Papers.arxiv_2608_24510.ticStride`: leaf-index stride strictly exceeding every leaf count.
* `Papers.arxiv_2608_24510.ticTreeGraph`: concrete `Graph` realizing `ticTree`.
* `Papers.arxiv_2608_24510.ticHostGraph`: parameter-only concrete `Graph` realizing
  `ticFixedHostLayout` (Remark 2).

## Main results

* `Papers.arxiv_2608_24510.ticTree_iso_ticTreeGraph`: `ticTree ≃g (ticTreeGraph ...).induced`.
* `Papers.arxiv_2608_24510.ticFixedHost_iso_ticHostGraph`:
  `(ticFixedHostLayout ...).toSimpleGraph ≃g (ticHostGraph ...).induced`.
-/

public section

namespace Papers.arxiv_2608_24510

open SimpleGraph Cslib.Complexity

/-! ### Auxiliary stride-injectivity, isomorphism, and trivial YES/NO helpers -/

private theorem nat_stride_inj {S a₁ b₁ a₂ b₂ : ℕ} (h : a₁ * S + b₁ = a₂ * S + b₂)
    (hb₁ : b₁ < S) (hb₂ : b₂ < S) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ + 1) * S ≤ a₂ * S := Nat.mul_le_mul_right S hlt
      nlinarith
    · have : (a₂ + 1) * S ≤ a₁ * S := Nat.mul_le_mul_right S hgt
      nlinarith
  subst ha
  exact ⟨rfl, by omega⟩

/-! ### Stride-encoded concrete graphs `ticTreeGraph` and `ticHostGraph` -/

/-- Leaf stride `S = ticK2 n B + B + 1`, strictly exceeding every leaf index in `TiCV` and
`TiCHostV`. -/
def ticStride (n B : ℕ) : ℕ := ticK2 n B + B + 1

/-- Unfolding equation for `ticStride`. -/
theorem ticStride_eq (n B : ℕ) : ticStride n B = ticK2 n B + B + 1 := by unfold ticStride; rfl

/-- Stride-encoded concrete `Graph` realizing `ticTree hn a B` in polynomial size. -/
@[expose] def ticTreeGraph (n B : ℕ) (aList : List ℕ) : Graph :=
  let k1 := ticK1 n B
  let k2 := ticK2 n B
  let k2s := ticK2 n B + B - 3 * n - 1
  let S := ticStride n B
  let vBeta := (List.range n).map (6 * ·)
  let vBetaStar := (List.range k1).map fun k ↦ 1 + 6 * k
  let vAlpha := (List.range (3 * n)).map fun i ↦ 2 + 6 * i
  let vBetaLeaf := (List.range n).flatMap fun j ↦
    (List.range k2).map fun r ↦ 3 + 6 * (j * S + r)
  let vBetaStarLeaf := (List.range k1).flatMap fun k ↦
    (List.range k2s).map fun r ↦ 4 + 6 * (k * S + r)
  let vAlphaLeaf := aList.zipIdx.flatMap fun p ↦
    (List.range (p.1 - 1)).map fun r ↦ 5 + 6 * (p.2 * S + r)
  let eBeta := (List.range (n - 1)).map fun j ↦ (0, 6 * (j + 1))
  let eBetaStar := (List.range k1).map fun k ↦ (0, 1 + 6 * k)
  let eAlpha := (List.range (3 * n)).map fun i ↦ (0, 2 + 6 * i)
  let eBetaLeaf := (List.range n).flatMap fun j ↦
    (List.range k2).map fun r ↦ (6 * j, 3 + 6 * (j * S + r))
  let eBetaStarLeaf := (List.range k1).flatMap fun k ↦
    (List.range k2s).map fun r ↦ (1 + 6 * k, 4 + 6 * (k * S + r))
  let eAlphaLeaf := aList.zipIdx.flatMap fun p ↦
    (List.range (p.1 - 1)).map fun r ↦ (2 + 6 * p.2, 5 + 6 * (p.2 * S + r))
  ⟨vBeta ++ vBetaStar ++ vAlpha ++ vBetaLeaf ++ vBetaStarLeaf ++ vAlphaLeaf,
    eBeta ++ eBetaStar ++ eAlpha ++ eBetaLeaf ++ eBetaStarLeaf ++ eAlphaLeaf⟩

/-- Concrete vertex identifier of `v : TiCV a B` inside `ticTreeGraph`. -/
def ticTreeVertId {n : ℕ} (B : ℕ) {a : Fin (3 * n) → ℕ} : TiCV a B → ℕ
  | .beta j => 6 * j.val
  | .betaStar k => 1 + 6 * k.val
  | .alpha i => 2 + 6 * i.val
  | .betaLeaf j r => 3 + 6 * (j.val * ticStride n B + r.val)
  | .betaStarLeaf k r => 4 + 6 * (k.val * ticStride n B + r.val)
  | .alphaLeaf i r => 5 + 6 * (i.val * ticStride n B + r.val)

private theorem ticTreeVertId_inj {n : ℕ} {B : ℕ} {a : Fin (3 * n) → ℕ}
    (ha_lt : ∀ i, a i < B) :
    Function.Injective (ticTreeVertId (n := n) B (a := a)) := by
  intro u v h
  have hS : ticStride n B = ticK2 n B + B + 1 := ticStride_eq n B
  cases u with
  | alpha i₁ =>
    cases v <;> simp only [ticTreeVertId] at h <;> try omega
    exact congrArg TiCV.alpha (Fin.ext (by omega))
  | alphaLeaf i₁ r₁ =>
    cases v <;> simp only [ticTreeVertId] at h <;> try omega
    rename_i i₂ r₂
    have h1 := ha_lt i₁; have h2 := ha_lt i₂
    have heq : i₁.val * ticStride n B + r₁.val = i₂.val * ticStride n B + r₂.val := by omega
    obtain ⟨hi, hr⟩ := nat_stride_inj heq (by have := r₁.isLt; omega) (by have := r₂.isLt; omega)
    have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
    exact congrArg (TiCV.alphaLeaf i₁) (Fin.ext hr)
  | beta j₁ =>
    cases v <;> simp only [ticTreeVertId] at h <;> try omega
    exact congrArg TiCV.beta (Fin.ext (by omega))
  | betaLeaf j₁ r₁ =>
    cases v <;> simp only [ticTreeVertId] at h <;> try omega
    rename_i j₂ r₂
    have heq : j₁.val * ticStride n B + r₁.val = j₂.val * ticStride n B + r₂.val := by omega
    obtain ⟨hj, hr⟩ := nat_stride_inj heq (by have := r₁.isLt; omega) (by have := r₂.isLt; omega)
    have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
    exact congrArg (TiCV.betaLeaf j₁) (Fin.ext hr)
  | betaStar k₁ =>
    cases v <;> simp only [ticTreeVertId] at h <;> try omega
    exact congrArg TiCV.betaStar (Fin.ext (by omega))
  | betaStarLeaf k₁ r₁ =>
    cases v <;> simp only [ticTreeVertId] at h <;> try omega
    rename_i k₂ r₂
    have heq : k₁.val * ticStride n B + r₁.val = k₂.val * ticStride n B + r₂.val := by omega
    obtain ⟨hk, hr⟩ := nat_stride_inj heq (by have := r₁.isLt; omega) (by have := r₂.isLt; omega)
    have hk' : k₁ = k₂ := Fin.ext hk; subst hk'
    exact congrArg (TiCV.betaStarLeaf k₁) (Fin.ext hr)

/-- Concrete graph isomorphism `ticTree hn a B ≃g (ticTreeGraph n B aList).induced`. -/
theorem ticTree_iso_ticTreeGraph {n : ℕ} (hn : 1 ≤ n) {B : ℕ} {aList : List ℕ}
    (hlen : aList.length = 3 * n)
    (ha_lt : ∀ i : Fin (3 * n), aList[i.val]'(by rw [hlen]; exact i.isLt) < B) :
    let a : Fin (3 * n) → ℕ := fun i ↦ aList[i.val]'(by rw [hlen]; exact i.isLt)
    Nonempty (ticTree hn a B ≃g (ticTreeGraph n B aList).induced) := by
  intro a
  have hmem : ∀ v : TiCV a B, ticTreeVertId B v ∈ (ticTreeGraph n B aList).vertices := by
    intro v
    unfold ticTreeGraph
    dsimp only
    cases v with
    | beta j =>
      simp only [ticTreeVertId, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; exact ⟨j.val, j.isLt, rfl⟩
    | betaStar k =>
      simp only [ticTreeVertId, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; right; exact ⟨k.val, k.isLt, rfl⟩
    | alpha i =>
      simp only [ticTreeVertId, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; right; exact ⟨i.val, i.isLt, rfl⟩
    | betaLeaf j r =>
      simp only [ticTreeVertId, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; right; exact ⟨j.val, j.isLt, r.val, r.isLt, rfl⟩
    | betaStarLeaf k r =>
      simp only [ticTreeVertId, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; right; exact ⟨k.val, k.isLt, r.val, r.isLt, rfl⟩
    | alphaLeaf i r =>
      simp only [ticTreeVertId, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      right
      refine ⟨(a i, i.val), ?_, r.val, r.isLt, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [a, hlen, i.isLt]
  let φ : TiCV a B → {w // w ∈ (ticTreeGraph n B aList).vertices} :=
    fun v ↦ ⟨ticTreeVertId B v, hmem v⟩
  have hφ_inj : Function.Injective φ := fun u v h ↦
    ticTreeVertId_inj ha_lt (congrArg Subtype.val h)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    unfold ticTreeGraph at hw
    dsimp only at hw
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    rcases hw with (((((⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨i, hi, rfl⟩) |
      ⟨j, hj, r, hr, rfl⟩) | ⟨k, hk, r, hr, rfl⟩) | ⟨p, hp, r, hr, rfl⟩)
    · exact ⟨.beta ⟨j, hj⟩, rfl⟩
    · exact ⟨.betaStar ⟨k, hk⟩, rfl⟩
    · exact ⟨.alpha ⟨i, hi⟩, rfl⟩
    · exact ⟨.betaLeaf ⟨j, hj⟩ ⟨r, hr⟩, rfl⟩
    · exact ⟨.betaStarLeaf ⟨k, hk⟩ ⟨r, hr⟩, rfl⟩
    · have hzip := (List.mem_zipIdx_iff_getElem? (l := aList)).mp hp
      have hp2 : p.2 < 3 * n := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hzip; simp at hzip
      have hp1 : a ⟨p.2, hp2⟩ = p.1 := by
        have hlt : p.2 < aList.length := by omega
        rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hzip; exact hzip
      exact ⟨.alphaLeaf ⟨p.2, hp2⟩ ⟨r, by rw [hp1]; exact hr⟩, rfl⟩
  let e : TiCV a B ≃ {w // w ∈ (ticTreeGraph n B aList).vertices} :=
    Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hedge_iff : ∀ u v : TiCV a B,
      (ticTreeVertId B u, ticTreeVertId B v) ∈ (ticTreeGraph n B aList).edges ↔
        ticParent hn v = some u := by
    intro u v
    unfold ticTreeGraph
    dsimp only
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (((((⟨j, hj, hu, hv⟩ | ⟨k, hk, hu, hv⟩) | ⟨i, hi, hu, hv⟩) |
        ⟨j, hj, r, hr, hu, hv⟩) | ⟨k, hk, r, hr, hu, hv⟩) | ⟨p, hp, r, hr, hu, hv⟩)
      · have hu' : u = .beta ⟨0, hn⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hu.symm)
        have hv' : v = .beta ⟨j + 1, by omega⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hv.symm)
        rw [hu', hv', ticParent_beta]; simp
      · have hu' : u = .beta ⟨0, hn⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hu.symm)
        have hv' : v = .betaStar ⟨k, hk⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hv.symm)
        rw [hu', hv']; rfl
      · have hu' : u = .beta ⟨0, hn⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hu.symm)
        have hv' : v = .alpha ⟨i, hi⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hv.symm)
        rw [hu', hv']; rfl
      · have hu' : u = .beta ⟨j, hj⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hu.symm)
        have hv' : v = .betaLeaf ⟨j, hj⟩ ⟨r, hr⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hv.symm)
        rw [hu', hv']; rfl
      · have hu' : u = .betaStar ⟨k, hk⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hu.symm)
        have hv' : v = .betaStarLeaf ⟨k, hk⟩ ⟨r, hr⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hv.symm)
        rw [hu', hv']; rfl
      · have hzip := (List.mem_zipIdx_iff_getElem? (l := aList)).mp hp
        have hp2 : p.2 < 3 * n := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hzip; simp at hzip
        have hp1 : a ⟨p.2, hp2⟩ = p.1 := by
          have hlt : p.2 < aList.length := by omega
          rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hzip; exact hzip
        have hu' : u = .alpha ⟨p.2, hp2⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hu.symm)
        have hv' : v = .alphaLeaf ⟨p.2, hp2⟩ ⟨r, by rw [hp1]; exact hr⟩ :=
          ticTreeVertId_inj ha_lt (by simpa [ticTreeVertId] using hv.symm)
        rw [hu', hv']; rfl
    · intro hpar
      cases v with
      | beta j =>
        by_cases hj : j.val = 0
        · rw [ticParent_beta] at hpar; simp only [hj, ↓reduceIte] at hpar; cases hpar
        · rw [ticParent_beta] at hpar; simp only [hj, ↓reduceIte, Option.some.injEq] at hpar
          subst hpar
          left; left; left; left; left
          refine ⟨j.val - 1, by omega, rfl, ?_⟩
          simp only [ticTreeVertId]; omega
      | betaStar k =>
        rw [ticParent_betaStar, Option.some.injEq] at hpar; subst hpar
        left; left; left; left; right; exact ⟨k.val, k.isLt, rfl, rfl⟩
      | alpha i =>
        rw [ticParent_alpha, Option.some.injEq] at hpar; subst hpar
        left; left; left; right; exact ⟨i.val, i.isLt, rfl, rfl⟩
      | betaLeaf j r =>
        rw [ticParent_betaLeaf, Option.some.injEq] at hpar; subst hpar
        left; left; right; exact ⟨j.val, j.isLt, r.val, r.isLt, rfl, rfl⟩
      | betaStarLeaf k r =>
        rw [ticParent_betaStarLeaf, Option.some.injEq] at hpar; subst hpar
        left; right; exact ⟨k.val, k.isLt, r.val, r.isLt, rfl, rfl⟩
      | alphaLeaf i r =>
        rw [ticParent_alphaLeaf, Option.some.injEq] at hpar; subst hpar
        right
        refine ⟨(a i, i.val), ?_, r.val, r.isLt, rfl, rfl⟩
        rw [List.mem_zipIdx_iff_getElem?]; simp [a, hlen, i.isLt]
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  change (ticTreeGraph n B aList).induced.Adj (φ u) (φ v) ↔ (ticTree hn a B).Adj u v
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, ticTree_adj]
  change ticTreeVertId B u ≠ ticTreeVertId B v ∧
      ((ticTreeVertId B u, ticTreeVertId B v) ∈ (ticTreeGraph n B aList).edges ∨
       (ticTreeVertId B v, ticTreeVertId B u) ∈ (ticTreeGraph n B aList).edges) ↔
    ticParent hn u = some v ∨ ticParent hn v = some u
  rw [hedge_iff u v, hedge_iff v u, or_comm]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun heq ↦ ?_, h⟩
    have huv : u = v := ticTreeVertId_inj ha_lt heq
    subst huv
    exact (ticTree hn a B).loopless.irrefl u (ticTree_adj.mpr h)

/-- Parameter-only stride-encoded concrete `Graph` realizing `ticFixedHostLayout hn B`
(Remark 2, `main.tex:1742-1745`). -/
@[expose] def ticHostGraph (n B : ℕ) : Graph :=
  let k1 := ticK1 n B
  let half := k1 / 2
  let k2s := ticK2 n B + B - 3 * n - 1
  let Δ := ticDelta n B
  let S := ticStride n B
  let vSpine := (List.range (n + k1)).map (2 * ·)
  let vLeft := (List.range half).flatMap fun p ↦
    (List.range k2s).map fun r ↦ 1 + 2 * (p * S + r)
  let vMid := (List.range n).flatMap fun q ↦
    (List.range Δ).map fun r ↦ 1 + 2 * ((half + q) * S + r)
  let vRight := (List.range (k1 - half)).flatMap fun q ↦
    (List.range k2s).map fun r ↦ 1 + 2 * ((half + n + q) * S + r)
  let eSpine := (List.range (n + k1 - 1)).map fun p ↦ (2 * p, 2 * (p + 1))
  let eLeft := (List.range half).flatMap fun p ↦
    (List.range k2s).map fun r ↦ (2 * p, 1 + 2 * (p * S + r))
  let eMid := (List.range n).flatMap fun q ↦
    (List.range Δ).map fun r ↦ (2 * (half + q), 1 + 2 * ((half + q) * S + r))
  let eRight := (List.range (k1 - half)).flatMap fun q ↦
    (List.range k2s).map fun r ↦ (2 * (half + n + q), 1 + 2 * ((half + n + q) * S + r))
  ⟨vSpine ++ vLeft ++ vMid ++ vRight, eSpine ++ eLeft ++ eMid ++ eRight⟩

/-- Concrete vertex identifier of `v : TiCHostV n B` inside `ticHostGraph n B`. -/
def ticHostVertId {n B : ℕ} : TiCHostV n B → ℕ
  | .spineBeta j => 2 * (ticBetaPos B j).val
  | .spineBetaLeaf j r => 1 + 2 * ((ticBetaPos B j).val * ticStride n B + r.val)
  | .spineBetaStar k => 2 * (ticBetaStarPos B k).val
  | .spineBetaStarLeaf k r => 1 + 2 * ((ticBetaStarPos B k).val * ticStride n B + r.val)

private theorem ticBetaPos_range {n : ℕ} (B : ℕ) (j : Fin n) :
    ticK1 n B / 2 ≤ (ticBetaPos B j).val ∧ (ticBetaPos B j).val < ticK1 n B / 2 + n := by
  rw [ticBetaPos_val]; have := j.isLt; split_ifs <;> omega

private theorem ticBetaStarPos_range {n : ℕ} (B : ℕ) (k : Fin (ticK1 n B)) :
    (ticBetaStarPos B k).val < ticK1 n B / 2 ∨
    ticK1 n B / 2 + n ≤ (ticBetaStarPos B k).val := by
  rw [ticBetaStarPos_val]; have := k.isLt; split_ifs <;> omega

private theorem ticBetaPos_inj {n : ℕ} (B : ℕ) :
    Function.Injective (ticBetaPos (n := n) B) := fun j₁ j₂ h ↦ by
  have hv := congrArg Fin.val h
  rw [ticBetaPos_val, ticBetaPos_val] at hv
  have := j₁.isLt; have := j₂.isLt
  apply Fin.ext; split_ifs at hv <;> omega

private theorem ticBetaStarPos_inj {n : ℕ} (B : ℕ) :
    Function.Injective (ticBetaStarPos (n := n) B) := fun k₁ k₂ h ↦ by
  have hv := congrArg Fin.val h
  rw [ticBetaStarPos_val, ticBetaStarPos_val] at hv
  have := k₁.isLt; have := k₂.isLt
  apply Fin.ext; split_ifs at hv <;> omega

private theorem ticBetaPos_ne_ticBetaStarPos {n : ℕ} (B : ℕ)
    (j : Fin n) (k : Fin (ticK1 n B)) :
    (ticBetaPos B j).val ≠ (ticBetaStarPos B k).val := by
  have h1 := ticBetaPos_range B j
  have h2 := ticBetaStarPos_range B k
  omega

private theorem ticHostVertId_inj {n : ℕ} (B : ℕ) :
    Function.Injective (ticHostVertId (n := n) (B := B)) := by
  intro u v h
  have hS : ticStride n B = ticK2 n B + B + 1 := ticStride_eq n B
  have hD : ticDelta n B = ticK2 n B + B := ticDelta_eq n B
  cases u with
  | spineBeta j₁ =>
    cases v with
    | spineBeta j₂ =>
      simp only [ticHostVertId] at h
      exact congrArg TiCHostV.spineBeta (ticBetaPos_inj B (Fin.ext (by omega)))
    | spineBetaStar k₂ =>
      simp only [ticHostVertId] at h
      exact absurd (by omega) (ticBetaPos_ne_ticBetaStarPos B j₁ k₂)
    | spineBetaLeaf _ _ | spineBetaStarLeaf _ _ => simp only [ticHostVertId] at h; omega
  | spineBetaLeaf j₁ r₁ =>
    cases v with
    | spineBetaLeaf j₂ r₂ =>
      simp only [ticHostVertId] at h
      have heq : (ticBetaPos B j₁).val * ticStride n B + r₁.val =
          (ticBetaPos B j₂).val * ticStride n B + r₂.val := by omega
      obtain ⟨hp, hr⟩ := nat_stride_inj heq (by have := r₁.isLt; omega) (by have := r₂.isLt; omega)
      have hj : j₁ = j₂ := ticBetaPos_inj B (Fin.ext hp)
      subst hj; exact congrArg (TiCHostV.spineBetaLeaf j₁) (Fin.ext hr)
    | spineBetaStarLeaf k₂ r₂ =>
      simp only [ticHostVertId] at h
      have heq : (ticBetaPos B j₁).val * ticStride n B + r₁.val =
          (ticBetaStarPos B k₂).val * ticStride n B + r₂.val := by omega
      obtain ⟨hp, _⟩ := nat_stride_inj heq (by have := r₁.isLt; omega) (by have := r₂.isLt; omega)
      exact absurd hp (ticBetaPos_ne_ticBetaStarPos B j₁ k₂)
    | spineBeta _ | spineBetaStar _ => simp only [ticHostVertId] at h; omega
  | spineBetaStar k₁ =>
    cases v with
    | spineBeta j₂ =>
      simp only [ticHostVertId] at h
      exact absurd (by omega) (ticBetaPos_ne_ticBetaStarPos B j₂ k₁).symm
    | spineBetaStar k₂ =>
      simp only [ticHostVertId] at h
      exact congrArg TiCHostV.spineBetaStar (ticBetaStarPos_inj B (Fin.ext (by omega)))
    | spineBetaLeaf _ _ | spineBetaStarLeaf _ _ => simp only [ticHostVertId] at h; omega
  | spineBetaStarLeaf k₁ r₁ =>
    cases v with
    | spineBetaLeaf j₂ r₂ =>
      simp only [ticHostVertId] at h
      have heq : (ticBetaStarPos B k₁).val * ticStride n B + r₁.val =
          (ticBetaPos B j₂).val * ticStride n B + r₂.val := by omega
      obtain ⟨hp, _⟩ := nat_stride_inj heq (by have := r₁.isLt; omega) (by have := r₂.isLt; omega)
      exact absurd hp.symm (ticBetaPos_ne_ticBetaStarPos B j₂ k₁)
    | spineBetaStarLeaf k₂ r₂ =>
      simp only [ticHostVertId] at h
      have heq : (ticBetaStarPos B k₁).val * ticStride n B + r₁.val =
          (ticBetaStarPos B k₂).val * ticStride n B + r₂.val := by omega
      obtain ⟨hp, hr⟩ := nat_stride_inj heq (by have := r₁.isLt; omega) (by have := r₂.isLt; omega)
      have hk : k₁ = k₂ := ticBetaStarPos_inj B (Fin.ext hp)
      subst hk; exact congrArg (TiCHostV.spineBetaStarLeaf k₁) (Fin.ext hr)
    | spineBeta _ | spineBetaStar _ => simp only [ticHostVertId] at h; omega

/-- Concrete graph isomorphism
`(ticFixedHostLayout hn B).toSimpleGraph ≃g (ticHostGraph n B).induced`. -/
theorem ticFixedHost_iso_ticHostGraph {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    Nonempty ((ticFixedHostLayout hn B).toSimpleGraph ≃g (ticHostGraph n B).induced) := by
  let H := ticFixedHostLayout hn B
  have hS : ticStride n B = ticK2 n B + B + 1 := ticStride_eq n B
  have hD : ticDelta n B = ticK2 n B + B := ticDelta_eq n B
  have hmem : ∀ v : TiCHostV n B, ticHostVertId v ∈ (ticHostGraph n B).vertices := by
    intro v
    unfold ticHostGraph; dsimp only
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    cases v with
    | spineBeta j =>
      left; left; left; exact ⟨(ticBetaPos B j).val, (ticBetaPos B j).isLt, rfl⟩
    | spineBetaStar k =>
      left; left; left; exact ⟨(ticBetaStarPos B k).val, (ticBetaStarPos B k).isLt, rfl⟩
    | spineBetaLeaf j r =>
      have hr := ticBetaPos_range B j
      left; right
      refine ⟨(ticBetaPos B j).val - ticK1 n B / 2, by omega, r.val, r.isLt, ?_⟩
      simp only [ticHostVertId]; congr 1; congr 1; congr 1; congr 1; omega
    | spineBetaStarLeaf k r =>
      rcases ticBetaStarPos_range B k with hl | hr
      · left; left; right; exact ⟨(ticBetaStarPos B k).val, hl, r.val, r.isLt, rfl⟩
      · right
        have hlt := (ticBetaStarPos B k).isLt
        refine ⟨(ticBetaStarPos B k).val - (ticK1 n B / 2 + n), by omega, r.val, r.isLt, ?_⟩
        simp only [ticHostVertId]; congr 1; congr 1; congr 1; congr 1; omega
  have hpos_beta : ∀ q : ℕ, q < n → ∃ j : Fin n, (ticBetaPos B j).val = ticK1 n B / 2 + q := by
    intro q hq
    by_cases hmid : q = n / 2
    · exact ⟨⟨0, hn⟩, by rw [ticBetaPos_val]; simp [hmid]⟩
    · by_cases hlt : q < n / 2
      · refine ⟨⟨q + 1, by omega⟩, ?_⟩
        rw [ticBetaPos_val]
        have h1 : q + 1 ≠ 0 := by omega
        have h2 : q + 1 ≤ n / 2 := by omega
        simp only [h1, ↓reduceIte, h2]; omega
      · refine ⟨⟨q, hq⟩, ?_⟩
        rw [ticBetaPos_val]
        have h1 : q ≠ 0 := by omega
        have h2 : ¬(q ≤ n / 2) := by omega
        simp only [h1, ↓reduceIte, h2]
  have hpos_star_l : ∀ p : ℕ, p < ticK1 n B / 2 →
      ∃ k : Fin (ticK1 n B), (ticBetaStarPos B k).val = p := fun p hp ↦
    ⟨⟨p, by omega⟩, by rw [ticBetaStarPos_val]; simp only [hp, ↓reduceIte]⟩
  have hpos_star_r : ∀ q : ℕ, q < ticK1 n B - ticK1 n B / 2 →
      ∃ k : Fin (ticK1 n B), (ticBetaStarPos B k).val = ticK1 n B / 2 + n + q := fun q hq ↦ by
    refine ⟨⟨ticK1 n B / 2 + q, by omega⟩, ?_⟩
    rw [ticBetaStarPos_val]
    have hnot : ¬(ticK1 n B / 2 + q < ticK1 n B / 2) := by omega
    simp only [hnot, ↓reduceIte]; omega
  let φ : TiCHostV n B → {w // w ∈ (ticHostGraph n B).vertices} := fun v ↦ ⟨ticHostVertId v, hmem v⟩
  have hφ_inj : Function.Injective φ := fun u v h ↦
    ticHostVertId_inj B (congrArg Subtype.val h)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    unfold ticHostGraph at hw; dsimp only at hw
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    rcases hw with (((⟨p, hp, rfl⟩ | ⟨p, hp, r, hr, rfl⟩) |
      ⟨q, hq, r, hr, rfl⟩) | ⟨q, hq, r, hr, rfl⟩)
    · by_cases h1 : p < ticK1 n B / 2
      · obtain ⟨k, hk⟩ := hpos_star_l p h1
        exact ⟨.spineBetaStar k, Subtype.ext (by simp [φ, ticHostVertId, hk])⟩
      · by_cases h2 : p < ticK1 n B / 2 + n
        · obtain ⟨j, hj⟩ := hpos_beta (p - ticK1 n B / 2) (by omega)
          exact ⟨.spineBeta j, Subtype.ext (by simp [φ, ticHostVertId, hj]; omega)⟩
        · obtain ⟨k, hk⟩ := hpos_star_r (p - (ticK1 n B / 2 + n)) (by omega)
          exact ⟨.spineBetaStar k, Subtype.ext (by simp [φ, ticHostVertId, hk]; omega)⟩
    · obtain ⟨k, hk⟩ := hpos_star_l p hp
      exact ⟨.spineBetaStarLeaf k ⟨r, hr⟩, Subtype.ext (by simp [φ, ticHostVertId, hk])⟩
    · obtain ⟨j, hj⟩ := hpos_beta q hq
      exact ⟨.spineBetaLeaf j ⟨r, hr⟩, Subtype.ext (by simp [φ, ticHostVertId, hj])⟩
    · obtain ⟨k, hk⟩ := hpos_star_r q hq
      exact ⟨.spineBetaStarLeaf k ⟨r, hr⟩, Subtype.ext (by simp [φ, ticHostVertId, hk])⟩
  let e : TiCHostV n B ≃ {w // w ∈ (ticHostGraph n B).vertices} :=
    Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hseg_val : ∀ v : TiCHostV n B,
      (H.segIdx v).val = match v with
        | .spineBeta j | .spineBetaLeaf j _ => (ticBetaPos B j).val
        | .spineBetaStar k | .spineBetaStarLeaf k _ => (ticBetaStarPos B k).val := by
    intro v; cases v <;> rfl
  have hsp_iff : ∀ v : TiCHostV n B, H.IsSpine v ↔
      (∃ j, v = .spineBeta j) ∨ (∃ k, v = .spineBetaStar k) :=
    ticFixedHostLayout_isSpine_iff hn B
  have hdir_edge : ∀ u v : TiCHostV n B,
      (ticHostVertId u, ticHostVertId v) ∈ (ticHostGraph n B).edges ↔
        (H.IsSpine u ∧ H.IsSpine v ∧ (H.segIdx u).val + 1 = (H.segIdx v).val) ∨
        (H.IsSpine u ∧ H.IsLeg v ∧ H.segIdx u = H.segIdx v) := by
    intro u v
    unfold ticHostGraph; dsimp only
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    have hsp_id : ∀ x : TiCHostV n B, H.IsSpine x → ticHostVertId x = 2 * (H.segIdx x).val := by
      intro x hx; rcases (hsp_iff x).mp hx with ⟨j, rfl⟩ | ⟨k, rfl⟩ <;> rfl
    constructor
    · rintro (((⟨p, _, hu, hv⟩ | ⟨p, hp, r, hr, hu, hv⟩) |
        ⟨q, hq, r, hr, hu, hv⟩) | ⟨q, hq, r, hr, hu, hv⟩)
      · left
        have hsu : H.IsSpine u := by
          cases u <;> simp [ticHostVertId, hsp_iff] at hu ⊢; all_goals omega
        have hsv : H.IsSpine v := by
          cases v <;> simp [ticHostVertId, hsp_iff] at hv ⊢; all_goals omega
        rw [hsp_id u hsu] at hu; rw [hsp_id v hsv] at hv
        exact ⟨hsu, hsv, by omega⟩
      · right
        have hsu : H.IsSpine u := by
          cases u <;> simp [ticHostVertId, hsp_iff] at hu ⊢; all_goals omega
        have hlv : H.IsLeg v := (H.isLeg_iff_not_isSpine v).mpr fun hsv ↦ by
          rw [hsp_id v hsv] at hv; omega
        rw [hsp_id u hsu] at hu
        have hvs : (H.segIdx v).val = p := by
          cases v with
          | spineBeta _ | spineBetaStar _ =>
            exact absurd ((hsp_iff _).mpr (by simp)) ((H.isLeg_iff_not_isSpine _).mp hlv)
          | spineBetaLeaf j r' =>
            simp only [ticHostVertId] at hv
            have heq : p * ticStride n B + r = (ticBetaPos B j).val * ticStride n B + r'.val := by
              omega
            obtain ⟨h1, _⟩ := nat_stride_inj heq (by omega) (by have := r'.isLt; omega)
            rw [hseg_val]; exact h1.symm
          | spineBetaStarLeaf k r' =>
            simp only [ticHostVertId] at hv
            have heq : p * ticStride n B + r =
                (ticBetaStarPos B k).val * ticStride n B + r'.val := by omega
            obtain ⟨h1, _⟩ := nat_stride_inj heq (by omega) (by have := r'.isLt; omega)
            rw [hseg_val]; exact h1.symm
        exact ⟨hsu, hlv, Fin.ext (by omega)⟩
      · right
        have hsu : H.IsSpine u := by
          cases u <;> simp [ticHostVertId, hsp_iff] at hu ⊢; all_goals omega
        have hlv : H.IsLeg v := (H.isLeg_iff_not_isSpine v).mpr fun hsv ↦ by
          rw [hsp_id v hsv] at hv; omega
        rw [hsp_id u hsu] at hu
        have hvs : (H.segIdx v).val = ticK1 n B / 2 + q := by
          cases v with
          | spineBeta _ | spineBetaStar _ =>
            exact absurd ((hsp_iff _).mpr (by simp)) ((H.isLeg_iff_not_isSpine _).mp hlv)
          | spineBetaLeaf j r' =>
            simp only [ticHostVertId] at hv
            have heq : (ticK1 n B / 2 + q) * ticStride n B + r =
                (ticBetaPos B j).val * ticStride n B + r'.val := by omega
            obtain ⟨h1, _⟩ := nat_stride_inj heq (by omega) (by have := r'.isLt; omega)
            rw [hseg_val]; exact h1.symm
          | spineBetaStarLeaf k r' =>
            simp only [ticHostVertId] at hv
            have heq : (ticK1 n B / 2 + q) * ticStride n B + r =
                (ticBetaStarPos B k).val * ticStride n B + r'.val := by omega
            obtain ⟨h1, _⟩ := nat_stride_inj heq (by omega) (by have := r'.isLt; omega)
            rw [hseg_val]; exact h1.symm
        exact ⟨hsu, hlv, Fin.ext (by omega)⟩
      · right
        have hsu : H.IsSpine u := by
          cases u <;> simp [ticHostVertId, hsp_iff] at hu ⊢; all_goals omega
        have hlv : H.IsLeg v := (H.isLeg_iff_not_isSpine v).mpr fun hsv ↦ by
          rw [hsp_id v hsv] at hv; omega
        rw [hsp_id u hsu] at hu
        have hvs : (H.segIdx v).val = ticK1 n B / 2 + n + q := by
          cases v with
          | spineBeta _ | spineBetaStar _ =>
            exact absurd ((hsp_iff _).mpr (by simp)) ((H.isLeg_iff_not_isSpine _).mp hlv)
          | spineBetaLeaf j r' =>
            simp only [ticHostVertId] at hv
            have heq : (ticK1 n B / 2 + n + q) * ticStride n B + r =
                (ticBetaPos B j).val * ticStride n B + r'.val := by omega
            obtain ⟨h1, _⟩ := nat_stride_inj heq (by omega) (by have := r'.isLt; omega)
            rw [hseg_val]; exact h1.symm
          | spineBetaStarLeaf k r' =>
            simp only [ticHostVertId] at hv
            have heq : (ticK1 n B / 2 + n + q) * ticStride n B + r =
                (ticBetaStarPos B k).val * ticStride n B + r'.val := by omega
            obtain ⟨h1, _⟩ := nat_stride_inj heq (by omega) (by have := r'.isLt; omega)
            rw [hseg_val]; exact h1.symm
        exact ⟨hsu, hlv, Fin.ext (by omega)⟩
    · rintro (⟨hsu, hsv, hstep⟩ | ⟨hsu, hlv, hseg⟩)
      · left; left; left
        have hlt_v : (H.segIdx v).val < n + ticK1 n B := by
          rw [← ticFixedHostLayout_spine_length hn B]; exact (H.segIdx v).isLt
        refine ⟨(H.segIdx u).val, by omega, (hsp_id u hsu).symm, ?_⟩
        rw [hsp_id v hsv, hstep]
      · have hu_id := hsp_id u hsu
        have hsegv : (H.segIdx u).val = (H.segIdx v).val := congrArg Fin.val hseg
        cases v with
        | spineBeta _ | spineBetaStar _ =>
          exact absurd ((hsp_iff _).mpr (by simp)) ((H.isLeg_iff_not_isSpine _).mp hlv)
        | spineBetaLeaf j r =>
          have hr := ticBetaPos_range B j
          left; right
          refine ⟨(ticBetaPos B j).val - ticK1 n B / 2, by omega, r.val, r.isLt, ?_, ?_⟩
          · rw [hu_id, hsegv, hseg_val]; dsimp only; omega
          · simp only [ticHostVertId]; congr 1; congr 1; congr 1; congr 1; omega
        | spineBetaStarLeaf k r =>
          rcases ticBetaStarPos_range B k with hl | hr
          · left; left; right
            refine ⟨(ticBetaStarPos B k).val, hl, r.val, r.isLt, ?_, rfl⟩
            rw [hu_id, hsegv, hseg_val]
          · right
            have hlt := (ticBetaStarPos B k).isLt
            refine ⟨(ticBetaStarPos B k).val - (ticK1 n B / 2 + n), by omega, r.val, r.isLt,
              ?_, ?_⟩
            · rw [hu_id, hsegv, hseg_val]; dsimp only; omega
            · simp only [ticHostVertId]; congr 1; congr 1; congr 1; congr 1; omega
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  change (ticHostGraph n B).induced.Adj (φ u) (φ v) ↔ H.toSimpleGraph.Adj u v
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, H.toSimpleGraph_adj]
  change ticHostVertId u ≠ ticHostVertId v ∧
      ((ticHostVertId u, ticHostVertId v) ∈ (ticHostGraph n B).edges ∨
       (ticHostVertId v, ticHostVertId u) ∈ (ticHostGraph n B).edges) ↔ _
  rw [hdir_edge u v, hdir_edge v u]
  constructor
  · rintro ⟨_, (⟨hsu, hsv, hst⟩ | ⟨hsu, hlv, hsg⟩) | (⟨hsv, hsu, hst⟩ | ⟨hsv, hlu, hsg⟩)⟩
    · exact Or.inl ⟨hsu, hsv, Or.inl hst⟩
    · exact Or.inr (Or.inl ⟨hsu, hlv, hsg⟩)
    · exact Or.inl ⟨hsu, hsv, Or.inr hst⟩
    · exact Or.inr (Or.inr ⟨hlu, hsv, hsg.symm⟩)
  · intro h
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have huv : u = v := ticHostVertId_inj B heq
      subst huv
      exact H.toSimpleGraph.loopless.irrefl u ((H.toSimpleGraph_adj u u).mpr h)
    · rcases h with ⟨hsu, hsv, hst | hst⟩ | ⟨hsu, hlv, hsg⟩ | ⟨hlu, hsv, hsg⟩
      · exact Or.inl (Or.inl ⟨hsu, hsv, hst⟩)
      · exact Or.inr (Or.inl ⟨hsv, hsu, hst⟩)
      · exact Or.inl (Or.inr ⟨hsu, hlv, hsg⟩)
      · exact Or.inr (Or.inr ⟨hsv, hlu, hsg.symm⟩)

end Papers.arxiv_2608_24510
