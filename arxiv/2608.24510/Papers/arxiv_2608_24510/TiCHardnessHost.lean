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

public import Papers.arxiv_2608_24510.TiCHardnessSetup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Parameter-Only Fixed Host Caterpillar for Remark 2 (`TiCFixedHost`)

This module constructs the parameter-only host caterpillar `ticFixedHostLayout hn B` depending
solely on `(n, B)` (`main.tex:1742-1745`, Remark 2) and proves that for every 3-partition `f`,
the intended caterpillar `ticIntendedLayout hn a B f` is isomorphic to `ticFixedHostLayout hn B`.

## Main definitions

* `Papers.arxiv_2608_24510.TiCHostV`: vertex carrier of the parameter-only host caterpillar.
* `Papers.arxiv_2608_24510.ticFixedHostLayout`: parameter-only `ticDelta n B`-legged
  caterpillar layout on `TiCHostV n B`.

## Main results

* `Papers.arxiv_2608_24510.ticFixedHostLayout_isLeggedCaterpillar`:
  `ticFixedHostLayout hn B` is a `ticDelta n B`-legged caterpillar.
* `Papers.arxiv_2608_24510.ticIntendedLayout_iso_fixedHost`: every intended caterpillar
  `ticIntendedLayout hn a B f` is isomorphic to `ticFixedHostLayout hn B`.
-/

public section

namespace Papers.arxiv_2608_24510

/-- Vertex type of the parameter-only host caterpillar `C'` depending only on `(n, B)`
(`main.tex:1742-1745`, Remark 2): `n` segments with `ticDelta n B` legs and `ticK1 n B` segments
with `ticK2 n B + B - 3 * n - 1` legs. -/
inductive TiCHostV (n B : ℕ) : Type
  | spineBeta (j : Fin n)
  | spineBetaLeaf (j : Fin n) (r : Fin (ticDelta n B))
  | spineBetaStar (k : Fin (ticK1 n B))
  | spineBetaStarLeaf (k : Fin (ticK1 n B)) (r : Fin (ticK2 n B + B - 3 * n - 1))
  deriving DecidableEq

/-- Explicit equivalence from `TiCHostV n B` to a finite sum/product carrier. -/
def ticHostVEquiv (n B : ℕ) :
    TiCHostV n B ≃
      (Fin n ⊕ (Fin n × Fin (ticDelta n B))) ⊕
      (Fin (ticK1 n B) ⊕ (Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1))) where
  toFun
    | .spineBeta j => Sum.inl (Sum.inl j)
    | .spineBetaLeaf j r => Sum.inl (Sum.inr (j, r))
    | .spineBetaStar k => Sum.inr (Sum.inl k)
    | .spineBetaStarLeaf k r => Sum.inr (Sum.inr (k, r))
  invFun
    | Sum.inl (Sum.inl j) => .spineBeta j
    | Sum.inl (Sum.inr (j, r)) => .spineBetaLeaf j r
    | Sum.inr (Sum.inl k) => .spineBetaStar k
    | Sum.inr (Sum.inr (k, r)) => .spineBetaStarLeaf k r
  left_inv := fun v ↦ by cases v <;> rfl
  right_inv := fun v ↦ by rcases v with (j | ⟨j, r⟩) | (k | ⟨k, r⟩) <;> rfl

instance instFintypeTiCHostV (n B : ℕ) : Fintype (TiCHostV n B) :=
  Fintype.ofEquiv _ (ticHostVEquiv n B).symm

/-- Exact vertex count of `TiCHostV n B`: equals `ticNumVerts n B`. -/
theorem card_TiCHostV {n B : ℕ} (hB3 : 3 * n + 1 ≤ ticK2 n B + B) :
    Fintype.card (TiCHostV n B) = ticNumVerts n B := by
  rw [Fintype.card_congr (ticHostVEquiv n B)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [ticNumVerts_eq, ticK0_eq, ticDelta_eq]
  have hstar : ticK1 n B + ticK1 n B * (ticK2 n B + B - 3 * n - 1) =
      ticK1 n B * (ticK2 n B + B - 3 * n) := by
    cases h : ticK2 n B + B - 3 * n with
    | zero => omega
    | succ d => simp only [Nat.add_sub_cancel]; ring
  have hbeta : n + n * (ticK2 n B + B) = n * B + n * (ticK2 n B + 1) := by ring
  omega

/-- Spine vertex at index `p : Fin (n + ticK1 n B)` of `ticFixedHostLayout`. -/
@[expose] def ticHostSpineVert {n : ℕ} (hn : 1 ≤ n) (B : ℕ) (p : Fin (n + ticK1 n B)) :
    TiCHostV n B :=
  if h1 : p.val < ticK1 n B / 2 then .spineBetaStar ⟨p.val, by have := ticK1_ge_three n B; omega⟩
  else if h2 : p.val < ticK1 n B / 2 + n then
    if h3 : p.val = ticK1 n B / 2 + n / 2 then .spineBeta ⟨0, hn⟩
    else if h4 : p.val < ticK1 n B / 2 + n / 2 then
      .spineBeta ⟨p.val - ticK1 n B / 2 + 1, by omega⟩
    else .spineBeta ⟨p.val - ticK1 n B / 2, by omega⟩
  else .spineBetaStar ⟨p.val - n, by have := p.isLt; omega⟩

private theorem ticHostSpineVert_ticBetaPos {n : ℕ} (hn : 1 ≤ n) (B : ℕ) (j : Fin n) :
    ticHostSpineVert hn B (ticBetaPos B j) = .spineBeta j := by
  unfold ticHostSpineVert
  have hval := ticBetaPos_val B j
  have hj := j.isLt
  have hk := ticK1_ge_three n B
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte] at hval
    have hlt1 : ¬((ticBetaPos B j).val < ticK1 n B / 2) := by omega
    have hlt2 : (ticBetaPos B j).val < ticK1 n B / 2 + n := by omega
    have h3 : (ticBetaPos B j).val = ticK1 n B / 2 + n / 2 := by omega
    rw [dite_eq_right hlt1, dite_eq_left hlt2, dite_eq_left h3]
    congr 1; apply Fin.ext; dsimp only; omega
  · by_cases hle : j.val ≤ n / 2
    · simp only [h0, hle, ↓reduceIte] at hval
      have hlt1 : ¬((ticBetaPos B j).val < ticK1 n B / 2) := by omega
      have hlt2 : (ticBetaPos B j).val < ticK1 n B / 2 + n := by omega
      have hne : (ticBetaPos B j).val ≠ ticK1 n B / 2 + n / 2 := by omega
      have hlt3 : (ticBetaPos B j).val < ticK1 n B / 2 + n / 2 := by omega
      rw [dite_eq_right hlt1, dite_eq_left hlt2, dite_eq_right hne, dite_eq_left hlt3]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [h0, hle, ↓reduceIte] at hval
      have hlt1 : ¬((ticBetaPos B j).val < ticK1 n B / 2) := by omega
      have hlt2 : (ticBetaPos B j).val < ticK1 n B / 2 + n := by omega
      have hne : (ticBetaPos B j).val ≠ ticK1 n B / 2 + n / 2 := by omega
      have hlt3 : ¬((ticBetaPos B j).val < ticK1 n B / 2 + n / 2) := by omega
      rw [dite_eq_right hlt1, dite_eq_left hlt2, dite_eq_right hne, dite_eq_right hlt3]
      congr 1; apply Fin.ext; dsimp only; omega

private theorem ticHostSpineVert_ticBetaStarPos {n : ℕ} (hn : 1 ≤ n) (B : ℕ)
    (k : Fin (ticK1 n B)) :
    ticHostSpineVert hn B (ticBetaStarPos B k) = .spineBetaStar k := by
  unfold ticHostSpineVert
  have hval := ticBetaStarPos_val B k
  have hk := k.isLt
  by_cases h1 : k.val < ticK1 n B / 2
  · simp only [h1, ↓reduceIte] at hval
    have h1' : (ticBetaStarPos B k).val < ticK1 n B / 2 := by omega
    rw [dite_eq_left h1']
    congr 1; apply Fin.ext; dsimp only; omega
  · simp only [h1, ↓reduceIte] at hval
    have h1' : ¬((ticBetaStarPos B k).val < ticK1 n B / 2) := by omega
    have h2' : ¬((ticBetaStarPos B k).val < ticK1 n B / 2 + n) := by omega
    rw [dite_eq_right h1', dite_eq_right h2']
    congr 1; apply Fin.ext; dsimp only; omega

/-- `ticHostSpineVert` is injective on `Fin (n + ticK1 n B)`. -/
theorem ticHostSpineVert_inj {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    Function.Injective (ticHostSpineVert hn B) := by
  intro p q hpq
  have hp := p.isLt; have hq := q.isLt
  unfold ticHostSpineVert at hpq
  split_ifs at hpq <;>
    first
    | (apply Fin.ext; omega)
    | (apply Fin.ext; have hv := congrArg Fin.val (TiCHostV.spineBeta.inj hpq);
       dsimp only at hv; omega)
    | (apply Fin.ext; have hv := congrArg Fin.val (TiCHostV.spineBetaStar.inj hpq);
       dsimp only at hv; omega)

/-- Parameter-only fixed host caterpillar layout `C'` for Remark 2 (`TiCFixedHost`). -/
@[expose] def ticFixedHostLayout {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    CaterpillarLayout (TiCHostV n B) where
  spine := (List.finRange (n + ticK1 n B)).map (ticHostSpineVert hn B)
  segIdx
    | .spineBeta j => ⟨(ticBetaPos B j).val, by simp⟩
    | .spineBetaLeaf j _ => ⟨(ticBetaPos B j).val, by simp⟩
    | .spineBetaStar k => ⟨(ticBetaStarPos B k).val, by simp⟩
    | .spineBetaStarLeaf k _ => ⟨(ticBetaStarPos B k).val, by simp⟩
  spine_ne_nil := by
    have := ticK1_ge_three n B
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  spine_nodup := (List.nodup_finRange _).map (ticHostSpineVert_inj hn B)
  segIdx_spine := by
    intro i; apply Fin.ext
    have hi : i.val < n + ticK1 n B := by simpa using i.isLt
    have hget : ((List.finRange (n + ticK1 n B)).map (ticHostSpineVert hn B)).get i =
        ticHostSpineVert hn B ⟨i.val, hi⟩ := by simp
    rw [hget]; unfold ticHostSpineVert
    split_ifs with h1 h2 h3 h4
    · dsimp only at h1 ⊢
      rw [ticBetaStarPos_val]; simp only [h1, ↓reduceIte]
    · dsimp only at h3 ⊢
      rw [ticBetaPos_val]; simp only [↓reduceIte]; exact h3.symm
    · dsimp only at h1 h2 h3 h4 ⊢
      rw [ticBetaPos_val]
      have hne : i.val - ticK1 n B / 2 + 1 ≠ 0 := by omega
      have hle : i.val - ticK1 n B / 2 + 1 ≤ n / 2 := by omega
      simp only [hne, ↓reduceIte, hle]; omega
    · dsimp only at h1 h2 h3 h4 ⊢
      rw [ticBetaPos_val]
      have hne : i.val - ticK1 n B / 2 ≠ 0 := by omega
      have hle : ¬(i.val - ticK1 n B / 2 ≤ n / 2) := by omega
      simp only [hne, ↓reduceIte, hle]; omega
    · dsimp only at h1 h2 ⊢
      rw [ticBetaStarPos_val]
      have hnot : ¬(i.val - n < ticK1 n B / 2) := by omega
      simp only [hnot, ↓reduceIte]; omega

/-- Spine length of `ticFixedHostLayout`. -/
theorem ticFixedHostLayout_spine_length {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    (ticFixedHostLayout hn B).spine.length = n + ticK1 n B := by
  simp [ticFixedHostLayout]

/-- Characterization of spine vertices in `ticFixedHostLayout`. -/
theorem ticFixedHostLayout_isSpine_iff {n : ℕ} (hn : 1 ≤ n) (B : ℕ) (v : TiCHostV n B) :
    (ticFixedHostLayout hn B).IsSpine v ↔
      (∃ j, v = .spineBeta j) ∨ (∃ k, v = .spineBetaStar k) := by
  rw [(ticFixedHostLayout hn B).isSpine_iff_mem_spine]
  dsimp only [ticFixedHostLayout]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, hp⟩
    unfold ticHostSpineVert at hp; split_ifs at hp
    · exact Or.inr ⟨_, hp.symm⟩
    · exact Or.inl ⟨_, hp.symm⟩
    · exact Or.inl ⟨_, hp.symm⟩
    · exact Or.inl ⟨_, hp.symm⟩
    · exact Or.inr ⟨_, hp.symm⟩
  · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨ticBetaPos B j, ticHostSpineVert_ticBetaPos hn B j⟩
    · exact ⟨ticBetaStarPos B k, ticHostSpineVert_ticBetaStarPos hn B k⟩

/-- Exact leg counts of `ticFixedHostLayout hn B` at each `beta` and `betaStar` segment. -/
theorem ticFixedHostLayout_legs_card {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    (∀ j : Fin n,
      ((ticFixedHostLayout hn B).legs ⟨(ticBetaPos B j).val,
        by simp [ticFixedHostLayout]⟩).card = ticDelta n B) ∧
    (∀ k : Fin (ticK1 n B),
      ((ticFixedHostLayout hn B).legs ⟨(ticBetaStarPos B k).val,
        by simp [ticFixedHostLayout]⟩).card = ticK2 n B + B - 3 * n - 1) := by
  classical
  let H := ticFixedHostLayout hn B
  have hbinj : Function.Injective (ticBetaPos (n := n) B) := fun j₁ j₂ h ↦ by
    have := congrArg (ticHostSpineVert hn B) h
    rw [ticHostSpineVert_ticBetaPos, ticHostSpineVert_ticBetaPos] at this
    exact TiCHostV.spineBeta.inj this
  have hsinj : Function.Injective (ticBetaStarPos (n := n) B) := fun k₁ k₂ h ↦ by
    have := congrArg (ticHostSpineVert hn B) h
    rw [ticHostSpineVert_ticBetaStarPos, ticHostSpineVert_ticBetaStarPos] at this
    exact TiCHostV.spineBetaStar.inj this
  have hdisj : ∀ j k, ticBetaPos (n := n) B j ≠ ticBetaStarPos (n := n) B k := fun j k h ↦ by
    have := congrArg (ticHostSpineVert hn B) h
    rw [ticHostSpineVert_ticBetaPos, ticHostSpineVert_ticBetaStarPos] at this
    cases this
  constructor
  · intro j
    let p : Fin H.spine.length := ⟨(ticBetaPos B j).val, by simp [H, ticFixedHostLayout]⟩
    have hsp : H.spineVert p = .spineBeta j := by
      rw [CaterpillarLayout.spineVert_eq_get]
      dsimp only [H, p, ticFixedHostLayout]
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      exact ticHostSpineVert_ticBetaPos hn B j
    have hset : H.legs p =
        (Finset.univ : Finset (Fin (ticDelta n B))).image (.spineBetaLeaf j) := by
      ext v; rw [CaterpillarLayout.mem_legs, hsp]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      cases v with
      | spineBeta j' =>
        constructor
        · rintro ⟨h1, h2⟩
          have hj' : j' = j :=
            hbinj (Fin.ext (by simpa [H, ticFixedHostLayout, p] using congrArg Fin.val h1))
          exact absurd (congrArg TiCHostV.spineBeta hj') h2
        · rintro ⟨_, h⟩; cases h
      | spineBetaLeaf j' r =>
        constructor
        · rintro ⟨h1, _⟩
          have hj' : j' = j :=
            hbinj (Fin.ext (by simpa [H, ticFixedHostLayout, p] using congrArg Fin.val h1))
          subst hj'; exact ⟨r, rfl⟩
        · rintro ⟨r', h⟩; cases h; exact ⟨Fin.ext (by simp [H, ticFixedHostLayout, p]), by simp⟩
      | spineBetaStar k =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [H, ticFixedHostLayout, p] using congrArg Fin.val h1)).symm
            (hdisj j k)
        · rintro ⟨_, h⟩; cases h
      | spineBetaStarLeaf k r =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [H, ticFixedHostLayout, p] using congrArg Fin.val h1)).symm
            (hdisj j k)
        · rintro ⟨_, h⟩; cases h
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  · intro k
    let p : Fin H.spine.length := ⟨(ticBetaStarPos B k).val, by simp [H, ticFixedHostLayout]⟩
    have hsp : H.spineVert p = .spineBetaStar k := by
      rw [CaterpillarLayout.spineVert_eq_get]
      dsimp only [H, p, ticFixedHostLayout]
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      exact ticHostSpineVert_ticBetaStarPos hn B k
    have hset : H.legs p =
        (Finset.univ : Finset (Fin (ticK2 n B + B - 3 * n - 1))).image (.spineBetaStarLeaf k) := by
      ext v; rw [CaterpillarLayout.mem_legs, hsp]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      cases v with
      | spineBeta j =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [H, ticFixedHostLayout, p] using congrArg Fin.val h1))
            (hdisj j k)
        · rintro ⟨_, h⟩; cases h
      | spineBetaLeaf j r =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [H, ticFixedHostLayout, p] using congrArg Fin.val h1))
            (hdisj j k)
        · rintro ⟨_, h⟩; cases h
      | spineBetaStar k' =>
        constructor
        · rintro ⟨h1, h2⟩
          have hk' : k' = k :=
            hsinj (Fin.ext (by simpa [H, ticFixedHostLayout, p] using congrArg Fin.val h1))
          exact absurd (congrArg TiCHostV.spineBetaStar hk') h2
        · rintro ⟨_, h⟩; cases h
      | spineBetaStarLeaf k' r =>
        constructor
        · rintro ⟨h1, _⟩
          have hk' : k' = k :=
            hsinj (Fin.ext (by simpa [H, ticFixedHostLayout, p] using congrArg Fin.val h1))
          subst hk'; exact ⟨r, rfl⟩
        · rintro ⟨r', h⟩; cases h; exact ⟨Fin.ext (by simp [H, ticFixedHostLayout, p]), by simp⟩
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]

/-- `ticFixedHostLayout hn B` is a `ticDelta n B`-legged caterpillar. -/
theorem ticFixedHostLayout_isLeggedCaterpillar {n : ℕ} (hn : 1 ≤ n) {B : ℕ}
    (hB3 : 3 * n + 2 ≤ ticK2 n B + B) :
    IsLeggedCaterpillar (ticDelta n B) (ticFixedHostLayout hn B).toSimpleGraph := by
  classical
  let H := ticFixedHostLayout hn B
  have hcards := ticFixedHostLayout_legs_card hn B
  have hsurj : ∀ p : Fin H.spine.length,
      (∃ j : Fin n, p = ⟨(ticBetaPos B j).val, by simp [H, ticFixedHostLayout]⟩) ∨
      (∃ k : Fin (ticK1 n B), p = ⟨(ticBetaStarPos B k).val, by simp [H, ticFixedHostLayout]⟩) := by
    intro p
    have hp : p.val < n + ticK1 n B := by simpa [H, ticFixedHostLayout] using p.isLt
    let p' : Fin (n + ticK1 n B) := ⟨p.val, hp⟩
    cases hv : ticHostSpineVert hn B p' with
    | spineBeta j =>
      left; refine ⟨j, Fin.ext ?_⟩
      have h1 : ticHostSpineVert hn B (ticBetaPos B j) = ticHostSpineVert hn B p' := by
        rw [hv, ticHostSpineVert_ticBetaPos]
      exact (congrArg Fin.val (ticHostSpineVert_inj hn B h1)).symm
    | spineBetaStar k =>
      right; refine ⟨k, Fin.ext ?_⟩
      have h1 : ticHostSpineVert hn B (ticBetaStarPos B k) = ticHostSpineVert hn B p' := by
        rw [hv, ticHostSpineVert_ticBetaStarPos]
      exact (congrArg Fin.val (ticHostSpineVert_inj hn B h1)).symm
    | spineBetaLeaf _ _ | spineBetaStarLeaf _ _ =>
      unfold ticHostSpineVert at hv; split_ifs at hv
  have hmax : H.HasMaxLegs (ticDelta n B) := by
    rw [CaterpillarLayout.hasMaxLegs_iff]; intro p
    rcases hsurj p with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [hcards.1 j]
    · rw [hcards.2 k, ticDelta_eq]; omega
  have hpos : ∀ p : Fin H.spine.length, 0 < (H.legs p).card := fun p ↦ by
    rcases hsurj p with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [hcards.1 j, ticDelta_eq]; omega
    · rw [hcards.2 k]; omega
  exact H.toSimpleGraph_isLeggedCaterpillar_of_hasMaxLegs hmax (Or.inr ⟨hpos _, hpos _⟩)

/-- **Fixed-host isomorphism** (for Remark 2, `main.tex:1742-1745`): for any 3-partition `f`,
the intended caterpillar `ticIntendedLayout hn a B f` is isomorphic to the parameter-only host
caterpillar `ticFixedHostLayout hn B`. -/
theorem ticIntendedLayout_iso_fixedHost {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (ha_pos : ∀ i, 1 ≤ a i) (f : Fin (3 * n) → Fin n)
    (hf_sum : ∀ j : Fin n, (∑ i ∈ Finset.univ.filter fun i ↦ f i = j, a i) = B) :
    Nonempty ((ticIntendedLayout hn a B f).toSimpleGraph ≃g
      (ticFixedHostLayout hn B).toSimpleGraph) := by
  classical
  let L := ticIntendedLayout hn a B f
  let H := ticFixedHostLayout hn B
  have hlen : L.spine.length = H.spine.length := by
    rw [ticIntendedLayout_spine_length, ticFixedHostLayout_spine_length]
  have hlegs_L := ticIntendedLayout_legs_card hn ha_pos hf_sum
  have hlegs_H := ticFixedHostLayout_legs_card hn B
  have hlegs_eq : ∀ p : Fin L.spine.length,
      (L.legs p).card = (H.legs (finCongr hlen p)).card := by
    intro p
    have hp : p.val < n + ticK1 n B := by
      rw [← ticIntendedLayout_spine_length hn a B f]; exact p.isLt
    cases hv : ticHostSpineVert hn B ⟨p.val, hp⟩ with
    | spineBeta j =>
      have hp_val : p.val = (ticBetaPos B j).val := by
        have h1 : ticHostSpineVert hn B (ticBetaPos B j) = ticHostSpineVert hn B ⟨p.val, hp⟩ := by
          rw [hv, ticHostSpineVert_ticBetaPos]
        exact (congrArg Fin.val (ticHostSpineVert_inj hn B h1)).symm
      have hpL : p = ⟨(ticBetaPos B j).val,
          by rw [ticIntendedLayout_spine_length]; exact (ticBetaPos B j).isLt⟩ := Fin.ext hp_val
      have hpH : finCongr hlen p = ⟨(ticBetaPos B j).val,
          by rw [ticFixedHostLayout_spine_length]; exact (ticBetaPos B j).isLt⟩ := Fin.ext hp_val
      rw [hpH, hpL, hlegs_L.1 j, hlegs_H.1 j]
    | spineBetaStar k =>
      have hp_val : p.val = (ticBetaStarPos B k).val := by
        have h1 : ticHostSpineVert hn B (ticBetaStarPos B k) =
            ticHostSpineVert hn B ⟨p.val, hp⟩ := by
          rw [hv, ticHostSpineVert_ticBetaStarPos]
        exact (congrArg Fin.val (ticHostSpineVert_inj hn B h1)).symm
      have hpL : p = ⟨(ticBetaStarPos B k).val,
          by rw [ticIntendedLayout_spine_length]; exact (ticBetaStarPos B k).isLt⟩ := Fin.ext hp_val
      have hpH : finCongr hlen p = ⟨(ticBetaStarPos B k).val,
          by rw [ticFixedHostLayout_spine_length]; exact (ticBetaStarPos B k).isLt⟩ :=
        Fin.ext hp_val
      rw [hpH, hpL, hlegs_L.2 k, hlegs_H.2 k]
    | spineBetaLeaf _ _ | spineBetaStarLeaf _ _ =>
      unfold ticHostSpineVert at hv; split_ifs at hv
  let legEquiv : ∀ p : Fin L.spine.length,
      {v // v ∈ L.legs p} ≃ {w // w ∈ H.legs (finCongr hlen p)} := fun p ↦
    Fintype.equivOfCardEq (by simp [hlegs_eq p])
  let toFun : TiCV a B → TiCHostV n B := fun v ↦
    if hv : v = L.spineVert (L.segIdx v) then H.spineVert (finCongr hlen (L.segIdx v))
    else (legEquiv (L.segIdx v) ⟨v, (L.mem_legs _ v).mpr ⟨rfl, hv⟩⟩).1
  let invFun : TiCHostV n B → TiCV a B := fun w ↦
    if hw : w = H.spineVert (H.segIdx w) then L.spineVert ((finCongr hlen).symm (H.segIdx w))
    else ((legEquiv ((finCongr hlen).symm (H.segIdx w))).symm
      ⟨w, by rw [Equiv.apply_symm_apply]; exact (H.mem_legs _ w).mpr ⟨rfl, hw⟩⟩).1
  have hto_seg : ∀ v, H.segIdx (toFun v) = finCongr hlen (L.segIdx v) := by
    intro v; dsimp only [toFun]
    split_ifs with hv
    · exact H.segIdx_spineVert _
    · exact ((H.mem_legs _ _).mp (legEquiv (L.segIdx v) _).2).1
  have hto_sp : ∀ v, toFun v = H.spineVert (H.segIdx (toFun v)) ↔ v = L.spineVert (L.segIdx v) := by
    intro v; rw [hto_seg]; dsimp only [toFun]
    split_ifs with hv
    · exact ⟨fun _ ↦ hv, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h ((H.mem_legs _ _).mp (legEquiv (L.segIdx v) _).2).2,
        fun h ↦ absurd h hv⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro v; dsimp only [invFun]
    by_cases hv : v = L.spineVert (L.segIdx v)
    · have hw : toFun v = H.spineVert (H.segIdx (toFun v)) := (hto_sp v).mpr hv
      rw [dite_eq_left hw, hto_seg, Equiv.symm_apply_apply]; exact hv.symm
    · have hw : toFun v ≠ H.spineVert (H.segIdx (toFun v)) := fun h ↦ hv ((hto_sp v).mp h)
      simp only [hw, ↓reduceDIte]
      have hseg := hto_seg v
      have hkey : ∀ (p : Fin H.spine.length) (hp : p = finCongr hlen (L.segIdx v))
          (hmem : toFun v ∈ H.legs p),
          ((legEquiv ((finCongr hlen).symm p)).symm
            ⟨toFun v, by rw [Equiv.apply_symm_apply]; exact hmem⟩).1 = v := by
        intro p hp hmem; subst hp
        have heq_p : (finCongr hlen).symm (finCongr hlen (L.segIdx v)) = L.segIdx v :=
          Equiv.symm_apply_apply _ _
        generalize_proofs pf1
        revert pf1
        rw [heq_p]
        intro pf1
        have htv : (⟨toFun v, pf1⟩ : {w // w ∈ H.legs (finCongr hlen (L.segIdx v))}) =
            legEquiv (L.segIdx v) ⟨v, (L.mem_legs _ v).mpr ⟨rfl, hv⟩⟩ := by
          apply Subtype.ext; simp [toFun, hv]
        rw [htv, Equiv.symm_apply_apply]
      exact hkey (H.segIdx (toFun v)) hseg ((H.mem_legs _ _).mpr ⟨rfl, hw⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro w
    have hinv_seg : L.segIdx (invFun w) = (finCongr hlen).symm (H.segIdx w) := by
      dsimp only [invFun]; split_ifs with hw
      · exact L.segIdx_spineVert _
      · exact ((L.mem_legs _ _).mp ((legEquiv _).symm _).2).1
    dsimp only [toFun]
    by_cases hw : w = H.spineVert (H.segIdx w)
    · have hv : invFun w = L.spineVert (L.segIdx (invFun w)) := by
        rw [hinv_seg]; dsimp only [invFun]; rw [dite_eq_left hw]
      rw [dite_eq_left hv, hinv_seg, Equiv.apply_symm_apply]; exact hw.symm
    · have hv : invFun w ≠ L.spineVert (L.segIdx (invFun w)) := by
        rw [hinv_seg]; dsimp only [invFun]; rw [dite_eq_right hw]
        exact ((L.mem_legs _ _).mp ((legEquiv _).symm _).2).2
      rw [dite_eq_right hv]
      have hkey : ∀ (p : Fin L.spine.length) (hp : p = (finCongr hlen).symm (H.segIdx w))
          (hmem : invFun w ∈ L.legs p),
          (legEquiv p ⟨invFun w, hmem⟩).1 = w := by
        intro p hp hmem; subst hp
        have hiw : (⟨invFun w, hmem⟩ : {v // v ∈ L.legs ((finCongr hlen).symm (H.segIdx w))}) =
            (legEquiv ((finCongr hlen).symm (H.segIdx w))).symm
              ⟨w, by rw [Equiv.apply_symm_apply]; exact (H.mem_legs _ w).mpr ⟨rfl, hw⟩⟩ := by
          apply Subtype.ext; dsimp only [invFun]; rw [dite_eq_right hw]
        rw [hiw]
        exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      exact hkey (L.segIdx (invFun w)) hinv_seg ((L.mem_legs _ _).mpr ⟨rfl, hv⟩)
  let e : TiCV a B ≃ TiCHostV n B := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  change H.toSimpleGraph.Adj (toFun u) (toFun v) ↔ L.toSimpleGraph.Adj u v
  rw [H.toSimpleGraph_adj, L.toSimpleGraph_adj]
  have hval : ∀ x, (H.segIdx (toFun x)).val = (L.segIdx x).val := fun x ↦ by
    rw [hto_seg]; rfl
  have hsp_iff : ∀ x, H.IsSpine (toFun x) ↔ L.IsSpine x := fun x ↦ by
    rw [H.isSpine_iff, L.isSpine_iff]; exact eq_comm.trans ((hto_sp x).trans eq_comm)
  have hleg_iff : ∀ x, H.IsLeg (toFun x) ↔ L.IsLeg x := fun x ↦ by
    rw [H.isLeg_iff_not_isSpine, L.isLeg_iff_not_isSpine, hsp_iff]
  have hseg_iff : H.segIdx (toFun u) = H.segIdx (toFun v) ↔ L.segIdx u = L.segIdx v := by
    rw [hto_seg, hto_seg, (finCongr hlen).injective.eq_iff]
  simp only [hsp_iff, hleg_iff, hval, hseg_iff]

end Papers.arxiv_2608_24510
