module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.BlowupProperties

import Mathlib.Tactic.Linarith

/-!
# Surplus-Index Counting and Two-Fat-End Contradiction

Proof under standard Lean axioms of Claim 2.5 and the interval-packing
two-fat-end contradiction (`not_isMaxAntipathLength_of_two_fat_ends`) from Gao–Lo
(`arXiv:2607.24738v1`, Section 2, lines 905–1112).

## Main declarations

- `Papers.arxiv_2607_24738.phi`, `Papers.arxiv_2607_24738.phi_reverse`,
  `Papers.arxiv_2607_24738.IsSurplus`, `Papers.arxiv_2607_24738.isSurplus_reverse_iff`
- `Papers.arxiv_2607_24738.clm_surplus_left_eq`,
  `Papers.arxiv_2607_24738.clm_surplus_right_eq`, `Papers.arxiv_2607_24738.clm_surplus_0`,
  `Papers.arxiv_2607_24738.clm_surplus_1`, `Papers.arxiv_2607_24738.clm_surplus_2`,
  `Papers.arxiv_2607_24738.clm_surplus_3`,
  `Papers.arxiv_2607_24738.not_isMaxAntipathLength_of_two_fat_ends`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Section 1: Pair Arc Sum `phi` and Surplus Predicate `IsSurplus` -/

section PhiAndSurplus

variable {V : Type*}

private lemma rev_val_eq {ℓ : ℕ} (v : Fin (2 * ℓ) → V) (a b : ℕ) (ha : a < 2 * ℓ)
    (hb : b < 2 * ℓ) (hsum : a + b + 1 = 2 * ℓ) : (v ∘ Fin.rev) ⟨a, ha⟩ = v ⟨b, hb⟩ := by
  simp only [comp_apply, Fin.rev]; congr 1; exact Fin.ext (by dsimp; omega)

private lemma rev_pair_eq [DecidableEq V] {ℓ i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ)
    (v : Fin (2 * ℓ) → V) :
    ({(v ∘ Fin.rev) ⟨2 * (ℓ - i) - 1, by omega⟩,
        (v ∘ Fin.rev) ⟨2 * (ℓ - i), by omega⟩} : Finset V) =
      {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} := by
  rw [rev_val_eq v (2 * (ℓ - i) - 1) (2 * i) (by omega) (by omega) (by omega),
    rev_val_eq v (2 * (ℓ - i)) (2 * i - 1) (by omega) (by omega) (by omega), Finset.pair_comm]

/-- Combined arc count `e(V₀, {v_{2i}, v_{2i+1}}) + e({v_{2i}, v_{2i+1}}, V_last)` for
`1 ≤ i ≤ ℓ - 1`, and `0` outside that range. -/
noncomputable def phi (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) (i : ℕ) : ℕ := by
  classical
  exact if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then
    arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} +
      arcCountBetween D {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} V_last
  else 0

/-- Definitional unfolding of `phi`. -/
lemma phi_def (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) (i : ℕ) :
    phi D V₀ v V_last i = by
      classical
      exact if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then
        arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} +
          arcCountBetween D {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} V_last
      else 0 := (rfl)

@[simp, grind =] theorem phi_of_mem [DecidableEq V] {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ) :
    phi D V₀ v V_last i =
      arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} +
        arcCountBetween D {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} V_last := by
  classical rw [phi_def]; split_ifs with h <;> [congr!; exact absurd ⟨hi1, hiℓ⟩ h]

theorem phi_of_not_mem {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} {i : ℕ} (hi : ¬ (1 ≤ i ∧ i + 1 ≤ ℓ)) :
    phi D V₀ v V_last i = 0 := by rw [phi_def]; split_ifs; rfl

/-- Reversal symmetry for `phi`: `φ(ℓ - i)` in `D.reverse` equals `φ(i)` in `D`. -/
theorem phi_reverse {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ) :
    phi D.reverse V_last (v ∘ Fin.rev) V₀ (ℓ - i) = phi D V₀ v V_last i := by
  classical
  rw [phi_of_mem (i := ℓ - i) (by omega) (by omega), phi_of_mem hi1 hiℓ,
    rev_pair_eq hi1 hiℓ v, arcCountBetween_reverse, arcCountBetween_reverse, add_comm]

theorem phi_le_two_mul (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) (i : ℕ) : phi D V₀ v V_last i ≤ 2 * (#V₀ + #V_last) := by
  classical
  by_cases hi : 1 ≤ i ∧ i + 1 ≤ ℓ
  · rw [phi_of_mem hi.1 hi.2]
    have := (arcCountBetween_le_mul D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩}).trans
      (Nat.mul_le_mul_left #V₀ Finset.card_le_two)
    have := (arcCountBetween_le_mul D {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} V_last).trans
      (Nat.mul_le_mul_right #V_last Finset.card_le_two)
    linarith
  · rw [phi_of_not_mem hi]; omega

/-- `IsSurplus D V₀ v V_last i` holds when `1 ≤ i ≤ ℓ - 1` and `φ(i) ≥ |V₀| + |V_last| + 1`. -/
def IsSurplus (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) (i : ℕ) : Prop :=
  (1 ≤ i ∧ i + 1 ≤ ℓ) ∧ #V₀ + #V_last + 1 ≤ phi D V₀ v V_last i

/-- Definitional unfolding of `IsSurplus`. -/
lemma isSurplus_def (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) (i : ℕ) : IsSurplus D V₀ v V_last i =
      ((1 ≤ i ∧ i + 1 ≤ ℓ) ∧ #V₀ + #V_last + 1 ≤ phi D V₀ v V_last i) := (rfl)

@[simp, grind =] theorem isSurplus_iff {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} {i : ℕ} : IsSurplus D V₀ v V_last i ↔
      (1 ≤ i ∧ i + 1 ≤ ℓ) ∧ #V₀ + #V_last + 1 ≤ phi D V₀ v V_last i := by rw [isSurplus_def]

theorem IsSurplus.bounds {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} {i : ℕ} (hi : IsSurplus D V₀ v V_last i) : 1 ≤ i ∧ i + 1 ≤ ℓ :=
  (isSurplus_iff.mp hi).1

theorem IsSurplus.left_or_right {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} {i : ℕ} (hi : IsSurplus D V₀ v V_last i) :
    IsLeftSurplus D V₀ v i ∨ IsRightSurplus D v V_last i := by
  classical
  obtain ⟨⟨hi1, hiℓ⟩, hphi⟩ := isSurplus_iff.mp hi
  rw [phi_of_mem hi1 hiℓ] at hphi
  by_contra hnone
  simp only [not_or, isLeftSurplus_iff, isRightSurplus_iff, not_exists, not_le] at hnone
  have := hnone.1 ⟨hi1, hiℓ⟩; have := hnone.2 ⟨hi1, hiℓ⟩; omega

theorem isSurplus_reverse_iff {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ) :
    IsSurplus D.reverse V_last (v ∘ Fin.rev) V₀ (ℓ - i) ↔ IsSurplus D V₀ v V_last i := by
  rw [isSurplus_iff, isSurplus_iff, phi_reverse hi1 hiℓ]
  exact ⟨fun ⟨_, hle⟩ ↦ ⟨⟨hi1, hiℓ⟩, by omega⟩, fun ⟨_, hle⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩

theorem phi_le_of_not_isSurplus {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} {i : ℕ} (hnot : ¬ IsSurplus D V₀ v V_last i) :
    phi D V₀ v V_last i ≤ #V₀ + #V_last := by
  by_cases hi : 1 ≤ i ∧ i + 1 ≤ ℓ
  · rw [isSurplus_iff] at hnot; by_contra hgt; exact hnot ⟨hi, by omega⟩
  · rw [phi_of_not_mem hi]; omega

private lemma phi_of_isLeftSurplus [Fintype V] {D : Digraph V} {k ℓ : ℕ}
    {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    phi D V₀ v V_last i =
      #V₀ + 1 + #(outNeighborsIn D (v ⟨2 * i, by have := hi.bounds; omega⟩) V_last) := by
  classical
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  have hne : v ⟨2 * i - 1, by omega⟩ ≠ v ⟨2 * i, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  have hzero : outNeighborsIn D (v ⟨2 * i - 1, by omega⟩) V_last = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hy ↦
      (lem_property_i_not_adj_right hD hk hpseudo hmax hlt hblow hV₀ hi
        (mem_outNeighborsIn.mp hy).1).2 (mem_outNeighborsIn.mp hy).2
  rw [phi_of_mem hi1 hiℓ, lem_property_c_arcCountBetween hD hpseudo hmax hlt hblow hi,
    arcCountBetween_pair_left _ hne, hzero, Finset.card_empty, zero_add]

theorem phi_le_of_isLeftSurplus [Fintype V] {D : Digraph V} {k ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    phi D V₀ v V_last i ≤ #V₀ + #V_last + 1 := by
  classical
  have := phi_of_isLeftSurplus hD hk hpseudo hmax hlt hblow hV₀ hi
  have hle :
      #(outNeighborsIn D (v ⟨2 * i, by have := hi.bounds; omega⟩) V_last) ≤ #V_last :=
    card_outNeighborsIn_le
  omega

end PhiAndSurplus

/-! ### Section 2: Claim 2.5 -/

section ClaimSurplus

variable {V : Type*}

private lemma contra_antipath_succ {D : Digraph V} {ℓ : ℕ} {b : Bool} {L : List V}
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hL : D.IsAlternatingList b L)
    (hlen : L.length = 2 * ℓ + 3) : False :=
  hmax.not_containsAntipath_succ
    ((by simp [hlen] : L.length - 1 = 2 * ℓ + 2) ▸ hL.containsAntipath)

private lemma isAlternatingList_triple {D : Digraph V} {b : Bool} {u w z : V}
    (huw : u ≠ w) (hwz : w ≠ z) (huz : u ≠ z)
    (h1 : if b then D.Adj u w else D.Adj w u) (h2 : if b then D.Adj z w else D.Adj w z) :
    D.IsAlternatingList b [u, w, z] :=
  (isAlternatingList_pair hwz (by cases b <;> simpa using h2)).cons (b := b)
    (by simp [huw, huz]) (by simpa using h1)

private lemma triple_append_midSeg_rightEnd {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hℓ : 1 ≤ ℓ) {i : ℕ} (hi2 : 2 ≤ i) (hiℓ : i + 1 ≤ ℓ)
    {x x' y : V} (hx : x ∈ V₀) (hx' : x' ∈ V₀) (hxx' : x ≠ x') (hy : y ∈ V_last)
    (hx_in : D.Adj x (v ⟨2 * i - 3, by omega⟩)) (hx'_in : D.Adj x' (v ⟨2 * i - 3, by omega⟩))
    (hx'_next : D.Adj x' (v ⟨2 * i, by omega⟩)) :
    D.IsAlternatingList true
        ([x, v ⟨2 * i - 3, by omega⟩, x'] ++ (midSeg v (2 * i + 1) (2 * ℓ) ++ [y])) ∧
      ([x, v ⟨2 * i - 3, by omega⟩, x'] ++ (midSeg v (2 * i + 1) (2 * ℓ) ++ [y])).length =
        2 * ℓ + 4 - 2 * i ∧
      ([x, v ⟨2 * i - 3, by omega⟩, x'] ++
          (midSeg v (2 * i + 1) (2 * ℓ) ++ [y])).getLast (by simp) = y ∧
      (∀ w ∈ [x, v ⟨2 * i - 3, by omega⟩, x'] ++ (midSeg v (2 * i + 1) (2 * ℓ) ++ [y]),
        w ∈ midSeg v (2 * i + 1) (2 * ℓ) ∨ w = v ⟨2 * i - 3, by omega⟩ ∨
          w = x ∨ w = x' ∨ w = y) := by
  have htri : D.IsAlternatingList true [x, v ⟨2 * i - 3, by omega⟩, x'] :=
    isAlternatingList_triple (fun h ↦ hblow.notMem_left_mid ⟨2 * i - 3, by omega⟩ (h ▸ hx))
      (fun h ↦ hblow.notMem_left_mid ⟨2 * i - 3, by omega⟩ (h.symm ▸ hx')) hxx' hx_in hx'_in
  have hseg := hblow.isAlternatingList_midSeg_odd (a := 2 * i + 1) (b := 2 * ℓ)
    (by omega) (by omega) le_rfl
  have hseg_len : (midSeg v (2 * i + 1) (2 * ℓ)).length = 2 * ℓ - 2 * i := by
    rw [length_midSeg (by omega) le_rfl]; omega
  have hT := isAlternatingList_append_singleton_of_even hseg (by rw [hseg_len]; omega)
    (hblow.notMem_midSeg_of_mem_right hy (2 * i + 1) (2 * ℓ))
    (by rw [getLast_midSeg le_rfl]; exact hblow.adj_last_right hℓ hy)
  have hdisj : List.Disjoint [x, v ⟨2 * i - 3, by omega⟩, x']
      (midSeg v (2 * i + 1) (2 * ℓ) ++ [y]) := by
    intro w hw1 hw2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
    rcases List.mem_append.mp hw2 with h | h
    · rcases hw1 with rfl | rfl | rfl
      exacts [hblow.notMem_midSeg_of_mem_left hx (2 * i + 1) (2 * ℓ) h,
        notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i - 2) (by omega) (by omega)
          (.inl (by omega)) h, hblow.notMem_midSeg_of_mem_left hx' (2 * i + 1) (2 * ℓ) h]
    · rw [List.mem_singleton.mp h] at hw1; rcases hw1 with h | h | h
      exacts [Finset.disjoint_left.mp hblow.disjoint_ends (h ▸ hx) hy,
        hblow.notMem_right_mid ⟨2 * i - 3, by omega⟩ (h ▸ hy),
        Finset.disjoint_left.mp hblow.disjoint_ends (h ▸ hx') hy]
  have hQ := isAlternatingList_append_true_of_odd htri hT (by simp) hdisj
    (by rw [List.head_append_of_ne_nil hseg.ne_nil, head_midSeg]; exact hx'_next)
  refine ⟨hQ, by rw [List.length_append, List.length_append, hseg_len]; simp; omega,
    by rw [List.getLast_append_of_ne_nil _ hT.ne_nil, List.getLast_append_singleton], fun w hw ↦ ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw; tauto

private lemma disjoint_midSegRev_triple_midSeg {D : Digraph V} {ℓ b i : ℕ}
    {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hb1 : 1 ≤ b) (hbi : b ≤ 2 * i - 3)
    (hiℓ : i + 1 ≤ ℓ) {x x' y : V} (hx : x ∈ V₀) (hx' : x' ∈ V₀) (hy : y ∈ V_last)
    {Q : List V} (hQ_sub : ∀ w ∈ Q, w ∈ midSeg v (2 * i + 1) (2 * ℓ) ∨
      w = v ⟨2 * i - 3, by omega⟩ ∨ w = x ∨ w = x' ∨ w = y) :
    List.Disjoint (midSegRev v b 1) Q := by
  intro w hw1 hw2
  rcases hQ_sub w hw2 with hwseg | rfl | rfl | rfl | rfl
  exacts [disjoint_midSegRev_midSeg hblow.injective_mid (by omega) hw1 hwseg,
    notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i - 2) (by omega) (by omega)
      (.inr (by omega)) hw1,
    hblow.notMem_midSegRev_of_mem_left hx b 1 hw1, hblow.notMem_midSegRev_of_mem_left hx' b 1 hw1,
    hblow.notMem_midSegRev_of_mem_right hy b 1 hw1]

variable [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

private lemma arcCount_left_pred_eq [DecidableEq V] (hD : D.IsOriented)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hi : IsLeftSurplus D V₀ v i) (hi2 : 2 ≤ i) (hiℓ : i + 1 ≤ ℓ) :
    arcCountBetween D V₀ {v ⟨2 * i - 3, by omega⟩, v ⟨2 * i - 2, by omega⟩} =
      #(inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀) := by
  have hne : v ⟨2 * i - 3, by omega⟩ ≠ v ⟨2 * i - 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  have hzero : inNeighborsIn D (v ⟨2 * i - 2, by omega⟩) V₀ = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
      lem_property_c_not_adj_prev hD hpseudo hmax hlt hblow hV₀ hi _
        (mem_inNeighborsIn.mp hx).1 (mem_inNeighborsIn.mp hx).2
  rw [arcCountBetween_pair_right _ _ hne, hzero, Finset.card_empty, add_zero]

/-- Claim 2.5 (left surplus equality): if `i` is surplus and `V₀`-surplus, then
`φ(i) = |V₀| + |V_last| + 1`, `e({v_{2i}, v_{2i+1}}, V_last) = |V_last|`, `v_{2i+1}` beats
every vertex in `V_last`, and `i` is not `V_last`-surplus. -/
theorem clm_surplus_left_eq [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hsur : IsSurplus D V₀ v V_last i)
    (hleft : IsLeftSurplus D V₀ v i) :
    phi D V₀ v V_last i = #V₀ + #V_last + 1 ∧
      arcCountBetween D {v ⟨2 * i - 1, by have := hleft.bounds; omega⟩,
        v ⟨2 * i, by have := hleft.bounds; omega⟩} V_last = #V_last ∧
      (∀ y ∈ V_last, D.Adj (v ⟨2 * i, by have := hleft.bounds; omega⟩) y) ∧
      ¬ IsRightSurplus D v V_last i := by
  obtain ⟨hi1, hiℓ⟩ := hleft.bounds
  have hphi_ge := (isSurplus_iff.mp hsur).2
  have hphi_out := phi_of_isLeftSurplus hD hk hpseudo hmax hlt hblow hV₀ hleft
  have hle_out :
      #(outNeighborsIn D (v ⟨2 * i, by omega⟩) V_last) ≤ #V_last := card_outNeighborsIn_le
  have hout_eq : outNeighborsIn D (v ⟨2 * i, by omega⟩) V_last = V_last :=
    Finset.eq_of_subset_of_card_le outNeighborsIn_subset (by omega)
  have harc_left := lem_property_c_arcCountBetween hD hpseudo hmax hlt hblow hleft
  have hphi_mem := phi_of_mem (D := D) (V₀ := V₀) (v := v) (V_last := V_last) hi1 hiℓ
  refine ⟨by omega, by omega, fun y hy ↦ (mem_outNeighborsIn.mp (hout_eq ▸ hy)).2, fun hr ↦ ?_⟩
  obtain ⟨_, hge⟩ := isRightSurplus_iff.mp hr; omega

/-- Claim 2.5 (right surplus equality, dual of `clm_surplus_left_eq`). -/
theorem clm_surplus_right_eq [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV_last : 2 ≤ #V_last) {i : ℕ} (hsur : IsSurplus D V₀ v V_last i)
    (hright : IsRightSurplus D v V_last i) :
    phi D V₀ v V_last i = #V₀ + #V_last + 1 ∧
      arcCountBetween D V₀ {v ⟨2 * i - 1, by have := hright.bounds; omega⟩,
        v ⟨2 * i, by have := hright.bounds; omega⟩} = #V₀ ∧
      (∀ x ∈ V₀, D.Adj x (v ⟨2 * i - 1, by have := hright.bounds; omega⟩)) ∧
      ¬ IsLeftSurplus D V₀ v i := by
  obtain ⟨hi1, hiℓ⟩ := hright.bounds
  obtain ⟨hphi, harc, hadj, hnot⟩ := clm_surplus_left_eq (isOriented_reverse_iff.mpr hD) hk
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hV_last
    ((isSurplus_reverse_iff hi1 hiℓ).mpr hsur)
    ((isRightSurplus_iff_isLeftSurplus_reverse hi1 hiℓ).mp hright)
  rw [phi_reverse hi1 hiℓ] at hphi
  rw [rev_pair_eq hi1 hiℓ v, arcCountBetween_reverse] at harc
  refine ⟨by omega, harc, fun x hx ↦ ?_, fun hleft ↦ ?_⟩
  · have hstep := hadj x hx
    rwa [rev_val_eq v (2 * (ℓ - i)) (2 * i - 1) (by omega) (by omega) (by omega)] at hstep
  · obtain ⟨_, hge⟩ := isLeftSurplus_iff.mp hleft
    rw [← arcCountBetween_reverse, ← rev_pair_eq hi1 hiℓ v] at hge
    exact hnot (isRightSurplus_iff.mpr ⟨⟨by omega, by omega⟩, hge⟩)

/-- Claim 2.5(a): any surplus index `i` is exclusively `V₀`-surplus or `V_last`-surplus, and
satisfies `φ(i) = |V₀| + |V_last| + 1`. -/
theorem clm_surplus_0 (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀) (hV_last : 2 ≤ #V_last)
    {i : ℕ} (hsur : IsSurplus D V₀ v V_last i) :
    Xor (IsLeftSurplus D V₀ v i) (IsRightSurplus D v V_last i) ∧
      phi D V₀ v V_last i = #V₀ + #V_last + 1 := by
  classical
  rcases hsur.left_or_right with hl | hr
  · obtain ⟨hp, _, _, hn⟩ := clm_surplus_left_eq hD hk hpseudo hmax hlt hblow hV₀ hsur hl
    exact ⟨.inl ⟨hl, hn⟩, hp⟩
  · obtain ⟨hp, _, _, hn⟩ := clm_surplus_right_eq hD hk hpseudo hmax hlt hblow hV_last hsur hr
    exact ⟨.inr ⟨hr, hn⟩, hp⟩

/-- Claim 2.5(b): if `i` is surplus and `V₀`-surplus, then `φ(i - 1) ≤ |V₀| + |V_last| - 1` and
`φ(i - 1) + φ(i) ≤ 2(|V₀| + |V_last|)`. -/
theorem clm_surplus_1 (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀) (hV_last : 2 ≤ #V_last)
    {i : ℕ} (hsur : IsSurplus D V₀ v V_last i) (hleft : IsLeftSurplus D V₀ v i) :
    phi D V₀ v V_last (i - 1) ≤ #V₀ + #V_last - 1 ∧
      phi D V₀ v V_last (i - 1) + phi D V₀ v V_last i ≤ 2 * (#V₀ + #V_last) := by
  classical
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨hi2, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hleft
  have hphi_i := (clm_surplus_left_eq hD hk hpseudo hmax hlt hblow hV₀ hsur hleft).1
  have hne : v ⟨2 * i - 3, by omega⟩ ≠ v ⟨2 * i - 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  have hzero_out : outNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V_last = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hy ↦
      (lem_property_i_not_adj_right hD hk hpseudo hmax hlt hblow hV₀ hleft
        (mem_outNeighborsIn.mp hy).1).1 (mem_outNeighborsIn.mp hy).2
  have hphi_pred_eq : phi D V₀ v V_last (i - 1) =
      #(inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀) +
        #(outNeighborsIn D (v ⟨2 * i - 2, by omega⟩) V_last) := by
    rw [phi_of_mem (i := i - 1) (by omega) (by omega),
      show v ⟨2 * (i - 1) - 1, by omega⟩ = v ⟨2 * i - 3, by omega⟩ from
        congrArg v (Fin.ext (by dsimp; omega)),
      show v ⟨2 * (i - 1), by omega⟩ = v ⟨2 * i - 2, by omega⟩ from
        congrArg v (Fin.ext (by dsimp; omega)),
      arcCount_left_pred_eq hD hpseudo hmax hlt hblow hV₀ hleft hi2 hiℓ,
      arcCountBetween_pair_left _ hne, hzero_out, Finset.card_empty, zero_add]
  have hle_in : #(inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀) ≤ #V₀ := card_inNeighborsIn_le
  have hle_out :
      #(outNeighborsIn D (v ⟨2 * i - 2, by omega⟩) V_last) ≤ #V_last := card_outNeighborsIn_le
  suffices hpred : phi D V₀ v V_last (i - 1) ≤ #V₀ + #V_last - 1 by exact ⟨hpred, by omega⟩
  by_contra hgt
  have hin_eq : inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀ = V₀ :=
    Finset.eq_of_subset_of_card_le inNeighborsIn_subset (by omega)
  have hout_eq : outNeighborsIn D (v ⟨2 * i - 2, by omega⟩) V_last = V_last :=
    Finset.eq_of_subset_of_card_le outNeighborsIn_subset (by omega)
  have hall_in : ∀ x ∈ V₀, D.Adj x (v ⟨2 * i - 3, by omega⟩) :=
    fun x hx ↦ (mem_inNeighborsIn.mp (hin_eq ▸ hx)).2
  have hall_out : ∀ y ∈ V_last, D.Adj (v ⟨2 * i - 2, by omega⟩) y :=
    fun y hy ↦ (mem_outNeighborsIn.mp (hout_eq ▸ hy)).2
  obtain ⟨x, hx, x', hx', hxx'⟩ := Finset.one_lt_card.mp (by omega : 1 < #V₀)
  obtain ⟨y, hy, y', hy', hyy'⟩ := Finset.one_lt_card.mp (by omega : 1 < #V_last)
  have hS1 := hblow.isAlternatingList_midSegRev_odd (a := 1) (b := 2 * i - 3)
    (by omega) (by omega) (by omega) (by omega)
  have hS1_len : (midSegRev v (2 * i - 3) 1).length = 2 * i - 3 :=
    length_midSegRev (by omega) (by omega)
  obtain ⟨hQ, hQ_len, hQ_last, hQ_sub⟩ := triple_append_midSeg_rightEnd hblow hℓ hi2 hiℓ
    hx hx' hxx' hy (hall_in x hx) (hall_in x' hx')
    (lem_property_c_adj_next hD hpseudo hmax hlt hblow hleft x' hx')
  have hP := isAlternatingList_append_false_of_odd hS1 hQ (by rw [hS1_len]; omega)
    (disjoint_midSegRev_triple_midSeg hblow (by omega) le_rfl hiℓ hx hx' hy hQ_sub)
    (by rw [getLast_midSegRev]; simpa using hblow.adj_left_first hℓ hx)
  have hP_len : (midSegRev v (2 * i - 3) 1 ++
      ([x, v ⟨2 * i - 3, by omega⟩, x'] ++ (midSeg v (2 * i + 1) (2 * ℓ) ++ [y]))).length =
      2 * ℓ + 1 := by rw [List.length_append, hS1_len, hQ_len]; omega
  have htail := isAlternatingList_pair (b := true)
    (fun h ↦ hblow.notMem_right_mid ⟨2 * i - 2, by omega⟩ (h ▸ hy')) (hall_out y' hy')
  have hdisj2 : List.Disjoint
      (midSegRev v (2 * i - 3) 1 ++
        ([x, v ⟨2 * i - 3, by omega⟩, x'] ++ (midSeg v (2 * i + 1) (2 * ℓ) ++ [y])))
      [v ⟨2 * i - 2, by omega⟩, y'] := by
    intro w hw1 hw2
    rcases by simpa using hw2 with rfl | rfl <;> rcases List.mem_append.mp hw1 with h | h
    · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i - 1)
        (by omega) (by omega) (.inr (by omega)) h
    · rcases hQ_sub _ h with h | h | h | h | h
      exacts [notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i - 1)
          (by omega) (by omega) (.inl (by omega)) h,
        absurd (congrArg Fin.val (hblow.injective_mid h)) (by dsimp; omega),
        hblow.notMem_left_mid ⟨2 * i - 2, by omega⟩ (h ▸ hx),
        hblow.notMem_left_mid ⟨2 * i - 2, by omega⟩ (h ▸ hx'),
        hblow.notMem_right_mid ⟨2 * i - 2, by omega⟩ (h ▸ hy)]
    · exact hblow.notMem_midSegRev_of_mem_right hy' (2 * i - 3) 1 h
    · rcases hQ_sub _ h with h | h | h | h | h
      exacts [hblow.notMem_midSeg_of_mem_right hy' (2 * i + 1) (2 * ℓ) h,
        hblow.notMem_right_mid ⟨2 * i - 3, by omega⟩ (h ▸ hy'),
        Finset.disjoint_left.mp hblow.disjoint_ends (h ▸ hx) hy',
        Finset.disjoint_left.mp hblow.disjoint_ends (h ▸ hx') hy', hyy' h.symm]
  have hfinal := isAlternatingList_append_false_of_odd hP htail (by rw [hP_len]; omega) hdisj2
    (by rw [List.getLast_append_of_ne_nil _ hQ.ne_nil, hQ_last]; exact hall_out y hy)
  exact contra_antipath_succ hmax hfinal (by rw [List.length_append, hP_len]; simp)

/-- Claim 2.5(c): if `i` is surplus and `V_last`-surplus, then
`φ(i) + φ(i + 1) ≤ 2(|V₀| + |V_last|)`. -/
theorem clm_surplus_2 (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀) (hV_last : 2 ≤ #V_last)
    {i : ℕ} (hsur : IsSurplus D V₀ v V_last i) (hright : IsRightSurplus D v V_last i) :
    phi D V₀ v V_last i + phi D V₀ v V_last (i + 1) ≤ 2 * (#V₀ + #V_last) := by
  obtain ⟨hi1, _⟩ := lem_property_c_right_bounds hD hpseudo hmax hlt hblow hV_last hright
  have hrev := clm_surplus_1 (isOriented_reverse_iff.mpr hD) hk
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hV_last hV₀
    ((isSurplus_reverse_iff hi1 (by omega)).mpr hsur)
    ((isRightSurplus_iff_isLeftSurplus_reverse hi1 (by omega)).mp hright)
  rw [show ℓ - i - 1 = ℓ - (i + 1) by omega, phi_reverse hi1 (by omega),
    phi_reverse (i := i + 1) (by omega) (by omega)] at hrev
  omega

private lemma arcCount_left_pred_le_one [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) (hV_last : 2 ≤ #V_last) {i : ℕ}
    (hi : IsLeftSurplus D V₀ v i) (hprev : IsRightSurplus D v V_last (i - 2)) :
    arcCountBetween D V₀ {v ⟨2 * i - 3, by have := hi.bounds; have := hprev.bounds; omega⟩,
      v ⟨2 * i - 2, by have := hi.bounds; have := hprev.bounds; omega⟩} ≤ 1 := by
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨_, hiℓ⟩ := hi.bounds
  obtain ⟨hp1, _⟩ := lem_property_c_right_bounds hD hpseudo hmax hlt hblow hV_last hprev
  have hi3 : 3 ≤ i := by omega
  rw [arcCount_left_pred_eq hD hpseudo hmax hlt hblow hV₀ hi (by omega) hiℓ]
  by_contra hgt
  obtain ⟨x, hx, x', hx', hxx'⟩ := Finset.one_lt_card.mp (by omega :
    1 < #(inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀))
  obtain ⟨hxV, hx_adj⟩ := mem_inNeighborsIn.mp hx
  obtain ⟨hx'V, hx'_adj⟩ := mem_inNeighborsIn.mp hx'
  obtain ⟨y_prev, ⟨hy_prev, hy_out⟩, _⟩ :=
    lem_property_c_right_existsUnique_outNeighbor hD hpseudo hmax hlt hblow hprev
  have hrc := (lem_property_c_right hD hk hpseudo hmax hlt hblow hV_last hprev).2.2.1
  have hy_prev_adj : D.Adj (v ⟨2 * i - 4, by omega⟩) y_prev := by
    convert hy_out using 2; exact Fin.ext (by dsimp; omega)
  have hy_prev_adj2 : D.Adj (v ⟨2 * i - 5, by omega⟩) y_prev := by
    convert hrc y_prev hy_prev using 2; exact Fin.ext (by dsimp; omega)
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < #V_last)
  obtain ⟨y, hyV, hy_ne⟩ : ∃ y ∈ V_last, y ≠ y_prev := by
    by_cases h : y₁ = y_prev <;> [exact ⟨y₂, hy₂, fun e ↦ hy12 (h ▸ e.symm)⟩; exact ⟨y₁, hy₁, h⟩]
  let S := outNeighborsIn D (v ⟨2 * (i - 2), by omega⟩) Finset.univ \ (V_last ∪ blowupMidFinset v)
  have h4 : 4 ≤ #S :=
    lem_property_h_outNeighbors_right_ge_four hD hk hpseudo hmax hlt hblow hV_last hprev
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (s := S) (a := x)
    have := Finset.pred_card_le_card_erase (s := S.erase x) (a := x'); omega :
    0 < #((S.erase x).erase x'))
  obtain ⟨hz_ne_x', hz1⟩ := Finset.mem_erase.mp hz
  obtain ⟨hz_ne_x, hzS⟩ := Finset.mem_erase.mp hz1
  obtain ⟨hz_out, hz_not⟩ := Finset.mem_sdiff.mp hzS
  have hz_adj : D.Adj (v ⟨2 * i - 4, by omega⟩) z := by
    convert (mem_outNeighborsIn.mp hz_out).2 using 2; exact Fin.ext (by dsimp; omega)
  have hz_notV : z ∉ V_last := fun h ↦ hz_not (Finset.mem_union_left _ h)
  have hz_notMid : z ∉ blowupMidFinset v := fun h ↦ hz_not (Finset.mem_union_right _ h)
  have htri1 : D.IsAlternatingList false [z, v ⟨2 * i - 4, by omega⟩, y_prev] :=
    isAlternatingList_triple (fun h ↦ hz_notMid (h ▸ mem_blowupMidFinset.mpr ⟨_, rfl⟩))
      (fun h ↦ hblow.notMem_right_mid ⟨2 * i - 4, by omega⟩ (h ▸ hy_prev))
      (fun h ↦ hz_notV (h ▸ hy_prev)) hz_adj hy_prev_adj
  have hS1 := hblow.isAlternatingList_midSegRev_even (a := 1) (b := 2 * i - 4)
    (by omega) (by omega) (by omega) (by omega)
  have hS1_len : (midSegRev v (2 * i - 4) 1).length = 2 * i - 4 :=
    length_midSegRev (by omega) (by omega)
  have hdisj1 :
      List.Disjoint [z, v ⟨2 * i - 4, by omega⟩, y_prev] (midSegRev v (2 * i - 4) 1) := by
    intro w hw1 hw2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
    rcases hw1 with rfl | rfl | rfl
    exacts [hz_notMid (mem_blowupMidFinset_of_mem_midSegRev hw2),
      notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i - 3) (by omega) (by omega)
        (.inr (by omega)) hw2, hblow.notMem_midSegRev_of_mem_right hy_prev (2 * i - 4) 1 hw2]
  have hP1 := isAlternatingList_append_false_of_odd htri1 hS1 (by simp) hdisj1
    (by rw [head_midSegRev (by omega)]; exact hy_prev_adj2)
  have hP1_len : ([z, v ⟨2 * i - 4, by omega⟩, y_prev] ++ midSegRev v (2 * i - 4) 1).length =
      2 * i - 1 := by rw [List.length_append, hS1_len]; simp; omega
  obtain ⟨hQ, hQ_len, _, hQ_sub⟩ := triple_append_midSeg_rightEnd hblow hℓ (by omega) hiℓ hxV hx'V
    hxx' hyV hx_adj hx'_adj (lem_property_c_adj_next hD hpseudo hmax hlt hblow hi x' hx'V)
  have hdisj2 :
      List.Disjoint ([z, v ⟨2 * i - 4, by omega⟩, y_prev] ++ midSegRev v (2 * i - 4) 1)
        ([x, v ⟨2 * i - 3, by omega⟩, x'] ++ (midSeg v (2 * i + 1) (2 * ℓ) ++ [y])) := by
    refine List.disjoint_append_left.mpr ⟨fun w hw1 hw2 ↦ ?_,
      disjoint_midSegRev_triple_midSeg hblow (by omega) (by omega) hiℓ hxV hx'V hyV hQ_sub⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
    rcases hw1 with rfl | rfl | rfl <;> rcases hQ_sub _ hw2 with hwseg | heq | heq | heq | heq
    exacts [hz_notMid (mem_blowupMidFinset_of_mem_midSeg hwseg),
      hz_notMid (heq ▸ mem_blowupMidFinset.mpr ⟨_, rfl⟩), hz_ne_x heq, hz_ne_x' heq,
      hz_notV (heq ▸ hyV),
      notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i - 3)
        (by omega) (by omega) (.inl (by omega)) hwseg,
      absurd (congrArg Fin.val (hblow.injective_mid heq)) (by dsimp; omega),
      hblow.notMem_left_mid ⟨2 * i - 4, by omega⟩ (heq ▸ hxV),
      hblow.notMem_left_mid ⟨2 * i - 4, by omega⟩ (heq ▸ hx'V),
      hblow.notMem_right_mid ⟨2 * i - 4, by omega⟩ (heq ▸ hyV),
      hblow.notMem_midSeg_of_mem_right hy_prev (2 * i + 1) (2 * ℓ) hwseg,
      hblow.notMem_right_mid ⟨2 * i - 3, by omega⟩ (heq ▸ hy_prev),
      Finset.disjoint_left.mp hblow.disjoint_ends (heq ▸ hxV) hy_prev,
      Finset.disjoint_left.mp hblow.disjoint_ends (heq ▸ hx'V) hy_prev, hy_ne heq.symm]
  have hfinal := isAlternatingList_append_false_of_odd hP1 hQ (by rw [hP1_len]; omega) hdisj2
    (by rw [List.getLast_append_of_ne_nil _ hS1.ne_nil, getLast_midSegRev]
        simpa using hblow.adj_left_first hℓ hxV)
  exact contra_antipath_succ hmax hfinal (by rw [List.length_append, hP1_len, hQ_len]; omega)

/-- Claim 2.5(d): if `i` is surplus and `V₀`-surplus, and `i - 2` is surplus and `V_last`-surplus,
then `φ(i - 1) ≤ 2` and `φ(i) + φ(i - 1) + φ(i - 2) ≤ 3(|V₀| + |V_last|)`. -/
theorem clm_surplus_3 (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀) (hV_last : 2 ≤ #V_last)
    {i : ℕ} (hsur_i : IsSurplus D V₀ v V_last i) (hleft_i : IsLeftSurplus D V₀ v i)
    (hsur_prev : IsSurplus D V₀ v V_last (i - 2))
    (hright_prev : IsRightSurplus D v V_last (i - 2)) :
    phi D V₀ v V_last (i - 1) ≤ 2 ∧
      phi D V₀ v V_last i + phi D V₀ v V_last (i - 1) + phi D V₀ v V_last (i - 2) ≤
        3 * (#V₀ + #V_last) := by
  classical
  obtain ⟨_, hiℓ⟩ := hleft_i.bounds
  obtain ⟨hp1, _⟩ := hright_prev.bounds
  have hi3 : 3 ≤ i := by omega
  have h1 := arcCount_left_pred_le_one hD hk hpseudo hmax hlt hblow hV₀ hV_last hleft_i hright_prev
  have hi_rev : IsRightSurplus D.reverse (v ∘ Fin.rev) V₀ (ℓ - (i - 2) - 2) := by
    rw [show ℓ - (i - 2) - 2 = ℓ - i by omega, isRightSurplus_iff]
    obtain ⟨_, hge⟩ := isLeftSurplus_iff.mp hleft_i
    rw [← arcCountBetween_reverse, ← rev_pair_eq (i := i) (by omega) hiℓ v] at hge
    exact ⟨⟨by omega, by omega⟩, hge⟩
  have h2_rev := arcCount_left_pred_le_one (isOriented_reverse_iff.mpr hD) hk
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hV_last hV₀
    ((isRightSurplus_iff_isLeftSurplus_reverse (i := i - 2) hp1 (by omega)).mp hright_prev) hi_rev
  rw [rev_val_eq v (2 * (ℓ - (i - 2)) - 3) (2 * i - 2) (by omega) (by omega) (by omega),
    rev_val_eq v (2 * (ℓ - (i - 2)) - 2) (2 * i - 3) (by omega) (by omega) (by omega),
    Finset.pair_comm, arcCountBetween_reverse] at h2_rev
  have hphi_mid : phi D V₀ v V_last (i - 1) ≤ 2 := by
    rw [phi_of_mem (i := i - 1) (by omega) (by omega),
      show v ⟨2 * (i - 1) - 1, by omega⟩ = v ⟨2 * i - 3, by omega⟩ from
        congrArg v (Fin.ext (by dsimp; omega)),
      show v ⟨2 * (i - 1), by omega⟩ = v ⟨2 * i - 2, by omega⟩ from
        congrArg v (Fin.ext (by dsimp; omega))]; omega
  have hphi_i := (clm_surplus_0 hD hk hpseudo hmax hlt hblow hV₀ hV_last hsur_i).2
  have hphi_prev := (clm_surplus_0 hD hk hpseudo hmax hlt hblow hV₀ hV_last hsur_prev).2
  exact ⟨hphi_mid, by omega⟩

end ClaimSurplus

/-! ### Section 3: Interval-Packing Contradiction for Two Fat Ends -/

section TwoFatEndsContra

/-- No finite oriented digraph `D` with `1 ≤ k ≤ D.minPseudoSemidegree` and maximum antipath length
`2 * ℓ + 1 < 2 * k - 1` can admit a two-end antipath blow-up with `2 ≤ #V₀` and `2 ≤ #V_last`. -/
theorem not_isMaxAntipathLength_of_two_fat_ends {V : Type*} [Fintype V] {D : Digraph V}
    {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀) (hV_last : 2 ≤ #V_last) :
    False := by
  classical
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  let I : Finset ℕ := (Finset.Icc 1 ℓ).filter fun i ↦
    IsSurplus D V₀ v V_last i ∧ IsLeftSurplus D V₀ v i
  let Iminus : Finset ℕ := I.image fun i ↦ i - 1
  let J : Finset ℕ := (Finset.Icc 1 ℓ).filter fun j ↦
    IsSurplus D V₀ v V_last j ∧ IsRightSurplus D v V_last j
  let Jplus : Finset ℕ := J.image fun j ↦ j + 1
  have hI_sub : I ⊆ Finset.Icc 2 (ℓ - 1) := fun i hi ↦ Finset.mem_Icc.mpr
    ⟨(lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ (Finset.mem_filter.mp hi).2.2).1,
     by have := (Finset.mem_filter.mp hi).2.2.bounds; omega⟩
  have hJ_sub : J ⊆ Finset.Icc 1 (ℓ - 2) := fun j hj ↦ Finset.mem_Icc.mpr
    ⟨(lem_property_c_right_bounds hD hpseudo hmax hlt hblow hV_last
        (Finset.mem_filter.mp hj).2.2).1,
     by have := (lem_property_c_right_bounds hD hpseudo hmax hlt hblow hV_last
        (Finset.mem_filter.mp hj).2.2).2; omega⟩
  have hIm_I : ∀ a ∈ Iminus, a + 1 ∈ I ∧ 1 ≤ a ∧ a + 1 ≤ ℓ - 1 := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; have := Finset.mem_Icc.mp (hI_sub hi)
    exact ⟨by rwa [show i - 1 + 1 = i by omega], by omega, by omega⟩
  have hJp_J : ∀ a ∈ Jplus, a - 1 ∈ J ∧ 2 ≤ a ∧ a ≤ ℓ - 1 := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha; have := Finset.mem_Icc.mp (hJ_sub hj)
    exact ⟨by simpa using hj, by omega, by omega⟩
  have hIJ_disj : Disjoint I J := Finset.disjoint_left.mpr fun i hiI hiJ ↦
    (clm_surplus_left_eq hD hk hpseudo hmax hlt hblow hV₀
      (Finset.mem_filter.mp hiI).2.1 (Finset.mem_filter.mp hiI).2.2).2.2.2
      (Finset.mem_filter.mp hiJ).2.2
  have hdisj_AB : Disjoint (Iminus ∪ Jplus) (I ∪ J) := Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
    have hsur : IsSurplus D V₀ v V_last a := by
      rcases Finset.mem_union.mp ha2 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have h2 := (isSurplus_iff.mp hsur).2
    rcases Finset.mem_union.mp ha1 with ha | ha
    · have hi := (Finset.mem_filter.mp (hIm_I a ha).1).2
      have h1 := (clm_surplus_1 hD hk hpseudo hmax hlt hblow hV₀ hV_last hi.1 hi.2).1
      rw [show a + 1 - 1 = a by omega] at h1; omega
    · obtain ⟨hjJ, h2a, _⟩ := hJp_J a ha; have hj := (Finset.mem_filter.mp hjJ).2
      have hphi := (clm_surplus_0 hD hk hpseudo hmax hlt hblow hV₀ hV_last hj.1).2
      have h1 := clm_surplus_2 hD hk hpseudo hmax hlt hblow hV₀ hV_last hj.1 hj.2
      rw [show a - 1 + 1 = a by omega] at h1; omega
  let Sfun : ℕ → Finset ℕ := fun a ↦
    if a ∈ Iminus then if a ∈ Jplus then {a - 1, a, a + 1} else {a, a + 1}
    else if a ∈ Jplus then {a - 1, a} else ∅
  let S : Finset ℕ := (Iminus ∪ Jplus).biUnion Sfun
  have hSfun_mem : ∀ a ∈ Iminus ∪ Jplus, ∀ x ∈ Sfun a,
      (x = a) ∨ (a ∈ Iminus ∧ x = a + 1) ∨ (a ∈ Jplus ∧ x = a - 1) := fun a _ x hx ↦ by
    dsimp [Sfun] at hx
    by_cases haIm : a ∈ Iminus <;> by_cases haJp : a ∈ Jplus <;> simp [haIm, haJp] at hx <;> tauto
  have hS_sub : S ⊆ Finset.Icc 1 (ℓ - 1) := fun x hx ↦ by
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx; rw [Finset.mem_Icc]
    rcases hSfun_mem a ha x hxa with rfl | ⟨haIm, rfl⟩ | ⟨haJp, rfl⟩
    · rcases Finset.mem_union.mp ha with h | h <;>
        [have := (hIm_I _ h).2; have := (hJp_J _ h).2] <;> omega
    · have := (hIm_I _ haIm).2; omega
    · have := (hJp_J _ haJp).2; omega
  have hIJ_sub_S : I ∪ J ⊆ S := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxI | hxJ
    · have hicc := Finset.mem_Icc.mp (hI_sub hxI)
      have haIm : x - 1 ∈ Iminus := Finset.mem_image.mpr ⟨x, hxI, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨x - 1, Finset.mem_union_left _ haIm, ?_⟩
      by_cases hJp : x - 1 ∈ Jplus <;> simp [Sfun, haIm, hJp, show x - 1 + 1 = x by omega]
    · have haJp : x + 1 ∈ Jplus := Finset.mem_image.mpr ⟨x, hxJ, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨x + 1, Finset.mem_union_right _ haJp, ?_⟩
      by_cases hIm : x + 1 ∈ Iminus <;> simp [Sfun, haJp, hIm]
  have hSfun_disj : Set.PairwiseDisjoint (↑(Iminus ∪ Jplus) : Set ℕ) Sfun := by
    intro a ha b hb hab; rw [Finset.mem_coe] at ha hb
    refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
    rcases hSfun_mem a ha x hxa with rfl | ⟨haIm, rfl⟩ | ⟨haJp, rfl⟩ <;>
      rcases hSfun_mem b hb _ hxb with heq | ⟨hbIm, heq⟩ | ⟨hbJp, heq⟩
    exacts [hab heq,
      Finset.disjoint_left.mp hdisj_AB ha (Finset.mem_union_left _ (heq ▸ (hIm_I b hbIm).1)),
      Finset.disjoint_left.mp hdisj_AB ha (Finset.mem_union_right _ (heq ▸ (hJp_J b hbJp).1)),
      Finset.disjoint_left.mp hdisj_AB (heq ▸ hb) (Finset.mem_union_left _ (hIm_I a haIm).1),
      hab (by omega),
      Finset.disjoint_left.mp hIJ_disj (hIm_I a haIm).1 (heq ▸ (hJp_J b hbJp).1),
      Finset.disjoint_left.mp hdisj_AB (heq ▸ hb) (Finset.mem_union_right _ (hJp_J a haJp).1),
      Finset.disjoint_left.mp hIJ_disj (heq ▸ (hIm_I b hbIm).1) (hJp_J a haJp).1,
      have := (hJp_J a haJp).2.1; have := (hJp_J b hbJp).2.1; hab (by omega)]
  have hSfun_sum : ∀ a ∈ Iminus ∪ Jplus,
      ∑ j ∈ Sfun a, phi D V₀ v V_last j ≤ #(Sfun a) * (#V₀ + #V_last) := fun a ha ↦ by
    dsimp [Sfun]
    by_cases haIm : a ∈ Iminus <;> by_cases haJp : a ∈ Jplus
    · have hi := (Finset.mem_filter.mp (hIm_I a haIm).1).2
      have hj := (Finset.mem_filter.mp (hJp_J a haJp).1).2; have h2a := (hJp_J a haJp).2.1
      have hc := (clm_surplus_3 hD hk hpseudo hmax hlt hblow hV₀ hV_last hi.1 hi.2
        (by convert hj.1 using 1; omega) (by convert hj.2 using 1; omega)).2
      have h12 : a - 1 ∉ ({a, a + 1} : Finset ℕ) := by simp; omega
      have h23 : a ≠ a + 1 := by omega
      simp only [haIm, haJp, ↓reduceIte, Finset.sum_insert h12, Finset.sum_pair h23,
        Finset.card_insert_of_notMem h12, Finset.card_pair h23]
      rw [show a + 1 - 1 = a by omega, show a + 1 - 2 = a - 1 by omega] at hc; omega
    · have hi := (Finset.mem_filter.mp (hIm_I a haIm).1).2
      have hc := (clm_surplus_1 hD hk hpseudo hmax hlt hblow hV₀ hV_last hi.1 hi.2).2
      rw [show a + 1 - 1 = a by omega] at hc
      simp only [haIm, haJp, ↓reduceIte, Finset.sum_pair (by omega : a ≠ a + 1),
        Finset.card_pair (by omega : a ≠ a + 1)]; omega
    · have hj := (Finset.mem_filter.mp (hJp_J a haJp).1).2; have h2a := (hJp_J a haJp).2.1
      have hc := clm_surplus_2 hD hk hpseudo hmax hlt hblow hV₀ hV_last hj.1 hj.2
      rw [show a - 1 + 1 = a by omega] at hc
      simp only [haIm, haJp, ↓reduceIte, Finset.sum_pair (by omega : a - 1 ≠ a),
        Finset.card_pair (by omega : a - 1 ≠ a)]; omega
    · exact absurd ha (by simp [haIm, haJp])
  have hsum_S : ∑ j ∈ S, phi D V₀ v V_last j ≤ #S * (#V₀ + #V_last) :=
    (Finset.sum_biUnion hSfun_disj).trans_le
      ((Finset.sum_le_sum hSfun_sum).trans_eq
        (by rw [← Finset.sum_mul, ← Finset.card_biUnion hSfun_disj]))
  have hsum_rest : ∑ j ∈ Finset.Icc 1 (ℓ - 1) \ S, phi D V₀ v V_last j ≤
      #(Finset.Icc 1 (ℓ - 1) \ S) * (#V₀ + #V_last) :=
    (Finset.sum_le_sum fun j hj ↦ phi_le_of_not_isSurplus fun hsur ↦ by
      obtain ⟨hjIcc, hjnot⟩ := Finset.mem_sdiff.mp hj; have hjb := Finset.mem_Icc.mp hjIcc
      rcases hsur.left_or_right with hl | hr
      · exact hjnot (hIJ_sub_S (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjb.1, by omega⟩, hsur, hl⟩)))
      · exact hjnot (hIJ_sub_S (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjb.1, by omega⟩, hsur, hr⟩))))
      |>.trans_eq (by simp)
  have hsum_Icc : ∑ j ∈ Finset.Icc 1 (ℓ - 1), phi D V₀ v V_last j ≤
      (ℓ - 1) * (#V₀ + #V_last) := by
    rw [← Finset.sum_sdiff hS_sub]
    have hcard_eq : #(Finset.Icc 1 (ℓ - 1) \ S) + #S = ℓ - 1 := by
      rw [Finset.card_sdiff_add_card_eq_card hS_sub, Nat.card_Icc]; omega
    nlinarith
  have hleft_decomp := arcCountBetween_blowupMidFinset hℓ (D := D) V₀ hblow.injective_mid
  have hright_decomp :=
    arcCountBetween_blowupMidFinset hℓ (D := D.reverse) V_last hblow.reverse.injective_mid
  rw [arcCountBetween_reverse, blowupMidFinset_comp_rev] at hright_decomp
  have hmid_sum :
      (∑ i ∈ Finset.Icc 1 (ℓ - 1), if _ : 1 ≤ i ∧ i + 1 ≤ ℓ then
          arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} else 0) +
        (∑ i ∈ Finset.Icc 1 (ℓ - 1), if _ : 1 ≤ i ∧ i + 1 ≤ ℓ then
          arcCountBetween D.reverse V_last
            {(v ∘ Fin.rev) ⟨2 * i - 1, by omega⟩, (v ∘ Fin.rev) ⟨2 * i, by omega⟩} else 0) =
        ∑ i ∈ Finset.Icc 1 (ℓ - 1), phi D V₀ v V_last i := by
    have hrev :
        (∑ i ∈ Finset.Icc 1 (ℓ - 1), if _ : 1 ≤ i ∧ i + 1 ≤ ℓ then
            arcCountBetween D.reverse V_last
              {(v ∘ Fin.rev) ⟨2 * i - 1, by omega⟩, (v ∘ Fin.rev) ⟨2 * i, by omega⟩} else 0) =
          ∑ i ∈ Finset.Icc 1 (ℓ - 1), if _ : 1 ≤ i ∧ i + 1 ≤ ℓ then
            arcCountBetween D {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} V_last else 0 := by
      refine Finset.sum_bij (fun i _ ↦ ℓ - i)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨ℓ - j, by rw [Finset.mem_Icc] at hj ⊢; omega,
          by rw [Finset.mem_Icc] at hj; omega⟩)
        fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; split_ifs with h1 h2
          · rw [← arcCountBetween_reverse D, rev_val_eq v (2 * i - 1) (2 * (ℓ - i))
                (by omega) (by omega) (by omega),
              rev_val_eq v (2 * i) (2 * (ℓ - i) - 1) (by omega) (by omega) (by omega),
              Finset.pair_comm]
          · exact absurd ⟨by omega, by omega⟩ h2
          · exact absurd ⟨hi.1, by omega⟩ h1
          · rfl
    rw [hrev, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    split_ifs with h1 <;> [rw [phi_of_mem h1.1 h1.2]; exact absurd ⟨hi.1, by omega⟩ h1]
  have hupper :
      arcCountBetween D V₀ (blowupMidFinset v) + arcCountBetween D (blowupMidFinset v) V_last ≤
        (ℓ + 1) * (#V₀ + #V_last) := by
    have he1 := arcCountBetween_le_card_left D V₀ (v ⟨0, by omega⟩)
    have he2 := arcCountBetween_le_card_left D V₀ (v ⟨2 * ℓ - 1, by omega⟩)
    have he3 := arcCountBetween_le_card_left D.reverse V_last ((v ∘ Fin.rev) ⟨0, by omega⟩)
    have he4 :=
      arcCountBetween_le_card_left D.reverse V_last ((v ∘ Fin.rev) ⟨2 * ℓ - 1, by omega⟩)
    have hmul : 2 * (#V₀ + #V_last) + (ℓ - 1) * (#V₀ + #V_last) = (ℓ + 1) * (#V₀ + #V_last) := by
      rw [← Nat.add_mul, show 2 + (ℓ - 1) = ℓ + 1 by omega]
    linarith
  have hlower_left : k * #V₀ ≤ arcCountBetween D V₀ (blowupMidFinset v) := by
    rw [arcCountBetween_eq_sum_outDegree_of_subset fun x hx w hxw ↦
      lem_property_a hD hk hpseudo hmax hlt hblow hx hxw]
    exact (by simp [mul_comm] : k * #V₀ = ∑ _ ∈ V₀, k) ▸ Finset.sum_le_sum fun x hx ↦
      le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo (hblow.adj_left_first hℓ hx)
  have hlower_right : k * #V_last ≤ arcCountBetween D (blowupMidFinset v) V_last := by
    rw [arcCountBetween_eq_sum_inDegree_of_subset fun y hy u huy ↦
      lem_property_a_right hD hk hpseudo hmax hlt hblow hy huy]
    exact (by simp [mul_comm] : k * #V_last = ∑ _ ∈ V_last, k) ▸ Finset.sum_le_sum fun y hy ↦
      le_inDegree_of_le_minPseudoSemidegree_of_adj hpseudo (hblow.adj_last_right hℓ hy)
  have hk_le : k ≤ ℓ + 1 := Nat.le_of_mul_le_mul_right (by nlinarith) (by omega)
  omega

end TwoFatEndsContra

end Papers.arxiv_2607_24738
