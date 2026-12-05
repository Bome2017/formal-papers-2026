module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen He, Nika Salia, Casey Tompkins, Xiutao
   Zhu, "Turán-Type Extremal Results for Distance-$k$ Graphs", arXiv:2604.28060,
   https://arxiv.org/abs/2604.28060. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28060.DistanceThree.OddBasic

/-!
# Triangle-Free Distance-Three Graphs: Odd Order, Case 3 (`|X₃| ≥ 1`)

Eliminates Case 3 (`Odd n`, `19 ≤ n`, and `|X₃| ≥ 1`) in the proof of the Turán upper bound for
triangle-free distance-three graphs under standard Lean axioms:

- Uses `card_X2_X3_eq_one_and_eq_of_pos` to force `X₂ = X₃ = {a}` and `claim_2_1_odd_Y` to prove
  `Y₁ = ∅`.
- Eliminates `ℓ = 0` via `claim_odd2`, `G.Adj w₁ w₃`, `claim_2_1_odd_X`, and a shortest-path chase
  from `w₁` and `v` to a vertex `u'' ∈ Y \ {u, u'}`.
- Eliminates `ℓ = 2` by forcing `w₃ = v₁`, `{w₁, w₂} = {v₂, v₃}`, and `d_G(w₂, v') = 3`,
  contradicting `X₂ = X₃`.
- Eliminates `ℓ = 1` by combining `X₁ = X \ {v, a}` and `|Y₂|, |Y₃| ≥ (n - 7) / 2` with the forced
  distance-2 pair among `{w₁, w₃}` and `{w₂, w₃}`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_28060

/-! ## Section 1: Partition, Distance, and Edge-Counting Helpers -/

private theorem remEdges_swap12 {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (a b c : V) : remEdges H b a c = remEdges H a b c := by
  simp only [remEdges_def, H.adj_comm b a]; omega

private theorem remEdges_swap23 {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (a b c : V) : remEdges H a c b = remEdges H a b c := by
  simp only [remEdges_def, H.adj_comm c b]; omega

private theorem remEdges_eq_of_triple_eq {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {w₁ w₂ w₃ v₁ v₂ v₃ : V}
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (heq : ({w₁, w₂, w₃} : Finset V) = {v₁, v₂, v₃}) :
    remEdges H w₁ w₂ w₃ = remEdges H v₁ v₂ v₃ := by
  have h1 : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := heq ▸ by simp
  have h2 : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := heq ▸ by simp
  have h3 : w₃ ∈ ({v₁, v₂, v₃} : Finset V) := heq ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2 h3
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hw12
    | exact absurd rfl hw13
    | exact absurd rfl hw23
    | rfl
    | exact remEdges_swap23 H _ _ _
    | exact remEdges_swap12 H _ _ _
    | exact (remEdges_swap12 H _ _ _).trans (remEdges_swap23 H _ _ _)
    | exact (remEdges_swap23 H _ _ _).trans (remEdges_swap12 H _ _ _)
    | exact ((remEdges_swap12 H _ _ _).trans (remEdges_swap23 H _ _ _)).trans
        (remEdges_swap12 H _ _ _)

private theorem card_inter_le_sub_three {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {z a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hna : ¬ H.Adj z a) (hnb : ¬ H.Adj z b) (hnc : ¬ H.Adj z c) :
    #(H.neighborFinset z ∩ S) ≤ #S - 3 := by
  have hsub : H.neighborFinset z ∩ S ⊆ ((S.erase a).erase b).erase c := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnc (heq ▸ (H.mem_neighborFinset z x).mp (mem_inter.mp hx).1),
      Finset.mem_erase.mpr
        ⟨fun heq ↦ hnb (heq ▸ (H.mem_neighborFinset z x).mp (mem_inter.mp hx).1),
          Finset.mem_erase.mpr
            ⟨fun heq ↦ hna (heq ▸ (H.mem_neighborFinset z x).mp (mem_inter.mp hx).1),
              (mem_inter.mp hx).2⟩⟩⟩
  have hcard := Finset.card_le_card hsub
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hc' : c ∈ (S.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
  rw [Finset.card_erase_of_mem hc', Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha] at hcard
  omega

private theorem card_inter_le_sub_four {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {z a b c d : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hna : ¬ H.Adj z a) (hnb : ¬ H.Adj z b) (hnc : ¬ H.Adj z c) (hnd : ¬ H.Adj z d) :
    #(H.neighborFinset z ∩ S) ≤ #S - 4 := by
  have hsub : H.neighborFinset z ∩ S ⊆ (((S.erase a).erase b).erase c).erase d := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnd (heq ▸ (H.mem_neighborFinset z x).mp (mem_inter.mp hx).1),
      Finset.mem_erase.mpr
        ⟨fun heq ↦ hnc (heq ▸ (H.mem_neighborFinset z x).mp (mem_inter.mp hx).1),
          Finset.mem_erase.mpr
            ⟨fun heq ↦ hnb (heq ▸ (H.mem_neighborFinset z x).mp (mem_inter.mp hx).1),
              Finset.mem_erase.mpr
                ⟨fun heq ↦ hna (heq ▸ (H.mem_neighborFinset z x).mp (mem_inter.mp hx).1),
                  (mem_inter.mp hx).2⟩⟩⟩⟩
  have hcard := Finset.card_le_card hsub
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hc' : c ∈ (S.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
  have hd' : d ∈ ((S.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr
      ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, hd⟩⟩⟩
  rw [Finset.card_erase_of_mem hd', Finset.card_erase_of_mem hc', Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha] at hcard
  omega

private theorem edist_le_three_of_adj_adj_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) : G.edist a d ≤ 3 := by
  simpa using (SimpleGraph.Walk.cons h1 (.cons h2 (.cons h3 .nil))).edist_le

private theorem edist_eq_two_of_le_three_of_not_adj {V : Type*} {G : SimpleGraph V} {a b : V}
    (hne : a ≠ b) (hnadj : ¬ G.Adj a b) (hn3 : ¬ (G.distGraph 3).Adj a b)
    (hle : G.edist a b ≤ 3) : G.edist a b = 2 := by
  cases h : G.edist a b with
  | top => simp [h] at hle
  | coe m =>
    have hmle : m ≤ 3 := by rw [h] at hle; exact_mod_cast hle
    have hm0 : m ≠ 0 := fun hm ↦ hne (SimpleGraph.edist_eq_zero_iff.mp (by rw [h, hm]; rfl))
    have hm1 : m ≠ 1 := fun hm ↦
      hnadj (SimpleGraph.edist_eq_one_iff_adj.mp (by rw [h, hm]; rfl))
    have hm3 : m ≠ 3 := fun hm ↦
      hn3 (SimpleGraph.distGraph_adj.mpr ⟨hne, by rw [h, hm]⟩)
    have hm2 : m = 2 := by omega
    rw [hm2]; rfl

private theorem card_Y1_eq_zero_of_odd_case3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (hcf : H.CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #H.edgeFinset)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXcard : #X = (Fintype.card V - 3) / 2) (hYcard : #Y = (Fintype.card V - 3) / 2)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X)
    (hX2card : #(H.neighborFinset v₂ ∩ X) = 1) (hX3card : #(H.neighborFinset v₃ ∩ X) = 1) :
    #(H.neighborFinset v₁ ∩ Y) = 0 := by
  by_contra hne0
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
  have hyY : y ∈ Y := (mem_inter.mp hy).2
  have hyv1 : H.Adj y v₁ := ((H.mem_neighborFinset v₁ y).mp (mem_inter.mp hy).1).symm
  have h21 := claim_2_1_odd_Y H hcf (by omega) hodd he h12 h13 h23 hXY hXV hYV hcov hXind hYind
    hXcard hYcard hYdeg
  set X₁ := H.neighborFinset v₁ ∩ X
  set X₂ := H.neighborFinset v₂ ∩ X
  set X₃ := H.neighborFinset v₃ ∩ X
  have hell := remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  have hnp : ∀ (c : ℕ) (m : ℤ), (c : ℤ) * min m 0 ≤ 0 := fun _ _ ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (min_le_right _ _)
  have ht012 := hnp (countExact H Y v₁ v₂ v₃ {0, 1, 2}) (-((#(X₁ ∪ X₂ ∪ X₃) : ℤ)) + 3)
  have ht01 := hnp (countExact H Y v₁ v₂ v₃ {0, 1}) (-((#(X₁ ∪ X₂) : ℤ)) + 2)
  have ht02 := hnp (countExact H Y v₁ v₂ v₃ {0, 2}) (-((#(X₁ ∪ X₃) : ℤ)) + 2)
  have ht12 := hnp (countExact H Y v₁ v₂ v₃ {1, 2}) (-((#(X₂ ∪ X₃) : ℤ)) + 2)
  have ht0 := hnp (countExact H Y v₁ v₂ v₃ {0}) (-((#X₁ : ℤ)) + 1)
  have ht1 := hnp (countExact H Y v₁ v₂ v₃ {1}) (-((#X₂ : ℤ)) + 1)
  have ht2 := hnp (countExact H Y v₁ v₂ v₃ {2}) (-((#X₃ : ℤ)) + 1)
  by_cases hX1_ge3 : 3 ≤ #X₁
  · have hmask0 : (0 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ y := mem_nbhdMask.mpr hyv1
    have hcount_pos : ∀ A : Finset (Fin 3), nbhdMask H v₁ v₂ v₃ y = A →
        1 ≤ countExact H Y v₁ v₂ v₃ A := fun A hA ↦
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hA⟩⟩
    have hmul_le : ∀ (c : ℕ) (m : ℤ), 1 ≤ c → m ≤ -((#X₁ : ℤ)) + 3 →
        (c : ℤ) * min m 0 ≤ -((#X₁ : ℤ)) + 3 := fun c m hc hm ↦ by
      rw [min_eq_left (by omega)]
      exact (mul_le_mul_of_nonpos_right (by exact_mod_cast hc : (1 : ℤ) ≤ c) (by omega)).trans
        (by omega)
    have hcases : nbhdMask H v₁ v₂ v₃ y = {0, 1, 2} ∨ nbhdMask H v₁ v₂ v₃ y = {0, 1} ∨
        nbhdMask H v₁ v₂ v₃ y = {0, 2} ∨ nbhdMask H v₁ v₂ v₃ y = {0} := by
      by_cases h1 : (1 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ y <;>
        by_cases h2 : (2 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ y
      · left; ext i; fin_cases i <;> simp [hmask0, h1, h2]
      · right; left; ext i; fin_cases i <;> simp [hmask0, h1, h2]
      · right; right; left; ext i; fin_cases i <;> simp [hmask0, h1, h2]
      · right; right; right; ext i; fin_cases i <;> simp [hmask0, h1, h2]
    rcases hcases with hA | hA | hA | hA
    · have hc1 : #X₁ ≤ #(X₁ ∪ X₂ ∪ X₃) :=
        Finset.card_le_card (subset_union_left.trans subset_union_left)
      have hterm := hmul_le _ (-((#(X₁ ∪ X₂ ∪ X₃) : ℤ)) + 3) (hcount_pos _ hA) (by omega)
      omega
    · have hc1 : #X₁ ≤ #(X₁ ∪ X₂) := Finset.card_le_card subset_union_left
      have hterm := hmul_le _ (-((#(X₁ ∪ X₂) : ℤ)) + 2) (hcount_pos _ hA) (by omega)
      omega
    · have hc1 : #X₁ ≤ #(X₁ ∪ X₃) := Finset.card_le_card subset_union_left
      have hterm := hmul_le _ (-((#(X₁ ∪ X₃) : ℤ)) + 2) (hcount_pos _ hA) (by omega)
      omega
    · have hterm := hmul_le _ (-((#X₁ : ℤ)) + 1) (hcount_pos _ hA) (by omega)
      omega
  · omega

private theorem card_Y2_inter_Y3_ge_of_odd_case3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (hcf : H.CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #H.edgeFinset)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXcard : #X = (Fintype.card V - 3) / 2) (hYcard : #Y = (Fintype.card V - 3) / 2)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) (hY1z : #(H.neighborFinset v₁ ∩ Y) = 0)
    (hcase : (remEdges H v₁ v₂ v₃ = 0 ∧ 1 ≤ countExact H X v₁ v₂ v₃ {0, 1, 2}) ∨
      (remEdges H v₁ v₂ v₃ = 1 ∧ 1 ≤ countExact H X v₁ v₂ v₃ {1, 2})) :
    (Fintype.card V - 7) / 2 ≤ #((H.neighborFinset v₂ ∩ Y) ∩ (H.neighborFinset v₃ ∩ Y)) := by
  have h21X := claim_2_1_odd_X H hcf (by omega) hodd he h12 h13 h23 hXY hXV hYV hcov hXind hYind
    hXcard hYcard hXdeg
  set Y₁ := H.neighborFinset v₁ ∩ Y
  set Y₂ := H.neighborFinset v₂ ∩ Y
  set Y₃ := H.neighborFinset v₃ ∩ Y
  have hY1_empty : Y₁ = ∅ := Finset.card_eq_zero.mp hY1z
  have hnp : ∀ (c : ℕ) (m : ℤ), (c : ℤ) * min m 0 ≤ 0 := fun _ _ ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (min_le_right _ _)
  have ht012 := hnp (countExact H X v₁ v₂ v₃ {0, 1, 2}) (-((#(Y₁ ∪ Y₂ ∪ Y₃) : ℤ)) + 3)
  have ht01 := hnp (countExact H X v₁ v₂ v₃ {0, 1}) (-((#(Y₁ ∪ Y₂) : ℤ)) + 2)
  have ht02 := hnp (countExact H X v₁ v₂ v₃ {0, 2}) (-((#(Y₁ ∪ Y₃) : ℤ)) + 2)
  have ht12 := hnp (countExact H X v₁ v₂ v₃ {1, 2}) (-((#(Y₂ ∪ Y₃) : ℤ)) + 2)
  have ht0 := hnp (countExact H X v₁ v₂ v₃ {0}) (-((#Y₁ : ℤ)) + 1)
  have ht1 := hnp (countExact H X v₁ v₂ v₃ {1}) (-((#Y₂ : ℤ)) + 1)
  have ht2 := hnp (countExact H X v₁ v₂ v₃ {2}) (-((#Y₃ : ℤ)) + 1)
  have hcap := Finset.card_union_add_card_inter Y₂ Y₃
  have h2le : #Y₂ ≤ #(Y₂ ∪ Y₃) := Finset.card_le_card subset_union_left
  have h3le : #Y₃ ≤ #(Y₂ ∪ Y₃) := Finset.card_le_card subset_union_right
  obtain ⟨k, hk⟩ := hodd
  rcases hcase with ⟨hell0, hc123⟩ | ⟨hell1, hc12⟩
  · have hunion : Y₁ ∪ Y₂ ∪ Y₃ = Y₂ ∪ Y₃ := by rw [hY1_empty, Finset.empty_union]
    by_cases hU3 : 3 ≤ #(Y₂ ∪ Y₃)
    · have hterm : (countExact H X v₁ v₂ v₃ {0, 1, 2} : ℤ) *
          min (-((#(Y₁ ∪ Y₂ ∪ Y₃) : ℤ)) + 3) 0 ≤ -((#(Y₂ ∪ Y₃) : ℤ)) + 3 := by
        rw [hunion, min_eq_left (by omega)]
        exact (mul_le_mul_of_nonpos_right (by exact_mod_cast hc123 : (1 : ℤ) ≤ _)
          (by omega)).trans (by omega)
      omega
    · omega
  · by_cases hU2 : 2 ≤ #(Y₂ ∪ Y₃)
    · have hterm : (countExact H X v₁ v₂ v₃ {1, 2} : ℤ) *
          min (-((#(Y₂ ∪ Y₃) : ℤ)) + 2) 0 ≤ -((#(Y₂ ∪ Y₃) : ℤ)) + 2 := by
        rw [min_eq_left (by omega)]
        exact (mul_le_mul_of_nonpos_right (by exact_mod_cast hc12 : (1 : ℤ) ≤ _)
          (by omega)).trans (by omega)
      omega
    · omega

/-! ## Section 2: Subcases `ℓ = 0`, `ℓ = 2`, and `ℓ = 1` -/

section OddCase3Subcases

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ w₁ w₂ w₃ a v' u' : V}

private theorem odd_case3_ell_zero
    (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hcov_w : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {w₁, w₂, w₃} = Finset.univ)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (hXw2_eq : (G.distGraph 3).neighborFinset w₂ ∩ (G.distGraph 3).neighborFinset u =
      ((G.distGraph 3).neighborFinset u).erase v)
    (hv1_w2 : v₁ = w₂)
    (hY23_inter : (Fintype.card V - 7) / 2 ≤
      #(((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v) ∩
        ((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v)))
    (hvw1 : G.Adj v w₁) (hw1w2 : G.Adj w₁ w₂) (hw2u : G.Adj w₂ u)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (htrip : ({w₁, w₂, w₃} : Finset V) = {v₁, v₂, v₃}) (hnvw3 : ¬ G.Adj v w₃)
    (hv'X : v' ∈ (G.distGraph 3).neighborFinset u) (hvv' : G.Adj v v') (hv'w3 : G.Adj v' w₃)
    (hu'Y : u' ∈ (G.distGraph 3).neighborFinset v) (huu' : G.Adj u u') (hnw2u' : ¬ G.Adj w₂ u')
    (hu'w3 : G.Adj u' w₃) (hell0 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 0) : False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  obtain ⟨k, hk⟩ := hodd
  have h23_pair : (v₂ = w₁ ∧ v₃ = w₃) ∨ (v₂ = w₃ ∧ v₃ = w₁) := by
    have h2m : v₂ ∈ ({w₁, w₂, w₃} : Finset V) := htrip.symm ▸ by simp
    have h3m : v₃ ∈ ({w₁, w₂, w₃} : Finset V) := htrip.symm ▸ by simp
    simp only [mem_insert, mem_singleton] at h2m h3m
    rcases h2m with h2 | h2 | h2 <;> rcases h3m with h3 | h3 | h3
    · exact absurd (h2.trans h3.symm) h23
    · exact absurd (h3.trans hv1_w2.symm) h13.symm
    · exact Or.inl ⟨h2, h3⟩
    · exact absurd (h2.trans hv1_w2.symm) h12.symm
    · exact absurd (h2.trans hv1_w2.symm) h12.symm
    · exact absurd (h2.trans hv1_w2.symm) h12.symm
    · exact Or.inr ⟨h2, h3⟩
    · exact absurd (h3.trans hv1_w2.symm) h13.symm
    · exact absurd (h2.trans h3.symm) h23
  have hell0_w : remEdges (G.distGraph 3) w₁ w₂ w₃ = 0 :=
    (remEdges_eq_of_triple_eq (G.distGraph 3) hw12 hw13 hw23 htrip).trans hell0
  have hnw1w3_H : ¬ (G.distGraph 3).Adj w₁ w₃ := by
    intro h
    rw [remEdges_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)] at hell0_w
    omega
  -- Prove `G.Adj w₁ w₃`.
  have hw1w3 : G.Adj w₁ w₃ := by
    by_contra hnw1w3
    have hd2 : G.edist w₁ w₃ = 2 := edist_eq_two_of_le_three_of_not_adj hw13 hnw1w3 hnw1w3_H
      (edist_le_three_of_adj_adj_adj hvw1.symm hvv' hv'w3)
    obtain ⟨_, _, ⟨z, hw1z, hw3z⟩⟩ := SimpleGraph.edist_eq_two_iff.mp hd2
    have hm : z ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov_w ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hzX | hzY) | (rfl | rfl | rfl)
    · by_cases hzv : z = v
      · exact hnvw3 (hzv ▸ hw3z.symm)
      · have hzw2 : (G.distGraph 3).Adj w₂ z := ((G.distGraph 3).mem_neighborFinset w₂ z).mp
          (mem_inter.mp (hXw2_eq.symm ▸ Finset.mem_erase.mpr ⟨hzv, hzX⟩)).1
        exact not_adj_distGraph_three_of_common_adj hw1w2.symm hw1z hzw2
    · exact not_adj_distGraph_three_of_common_adj hvw1 hw1z
        (((G.distGraph 3).mem_neighborFinset v z).mp hzY)
    · exact hw1z.ne rfl
    · have hv'w2 : (G.distGraph 3).Adj z v' := ((G.distGraph 3).mem_neighborFinset z v').mp
        (mem_inter.mp (hXw2_eq.symm ▸ Finset.mem_erase.mpr ⟨hvv'.ne.symm, hv'X⟩)).1
      exact not_adj_distGraph_three_of_common_adj hw3z.symm hv'w3.symm hv'w2
    · exact hw3z.ne rfl
  -- Force `Y_{w₁} = Y_{w₃} = Y \ {u, u'}`.
  have hYw1_sub : (G.distGraph 3).neighborFinset w₁ ∩ Y ⊆ (Y.erase u).erase u' := fun y hy ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ not_adj_distGraph_three_of_common_adj hw1w3 hu'w3.symm
        (heq ▸ ((G.distGraph 3).mem_neighborFinset w₁ y).mp (mem_inter.mp hy).1),
      Finset.mem_erase.mpr ⟨fun heq ↦ not_adj_distGraph_three_of_common_adj hw1w2 hw2u
        (heq ▸ ((G.distGraph 3).mem_neighborFinset w₁ y).mp (mem_inter.mp hy).1),
        (mem_inter.mp hy).2⟩⟩
  have hYw3_sub : (G.distGraph 3).neighborFinset w₃ ∩ Y ⊆ (Y.erase u).erase u' := fun y hy ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ not_adj_distGraph_three_of_adj hu'w3.symm
        (heq ▸ ((G.distGraph 3).mem_neighborFinset w₃ y).mp (mem_inter.mp hy).1),
      Finset.mem_erase.mpr ⟨fun heq ↦ not_adj_distGraph_three_of_common_adj hu'w3.symm huu'.symm
        (heq ▸ ((G.distGraph 3).mem_neighborFinset w₃ y).mp (mem_inter.mp hy).1),
        (mem_inter.mp hy).2⟩⟩
  have herase_card : #((Y.erase u).erase u') = (Fintype.card V - 7) / 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huu'.ne.symm, hu'Y⟩),
      Finset.card_erase_of_mem huY]; omega
  have hYw1_ge : (Fintype.card V - 7) / 2 ≤ #((G.distGraph 3).neighborFinset w₁ ∩ Y) := by
    rcases h23_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hY23_inter.trans (Finset.card_le_card inter_subset_left)
    · exact hY23_inter.trans (Finset.card_le_card inter_subset_right)
  have hYw3_ge : (Fintype.card V - 7) / 2 ≤ #((G.distGraph 3).neighborFinset w₃ ∩ Y) := by
    rcases h23_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hY23_inter.trans (Finset.card_le_card inter_subset_right)
    · exact hY23_inter.trans (Finset.card_le_card inter_subset_left)
  have hYw1_eq : (G.distGraph 3).neighborFinset w₁ ∩ Y = (Y.erase u).erase u' :=
    Finset.eq_of_subset_of_card_le hYw1_sub (by omega)
  have hYw3_eq : (G.distGraph 3).neighborFinset w₃ ∩ Y = (Y.erase u).erase u' :=
    Finset.eq_of_subset_of_card_le hYw3_sub (by omega)
  -- Pick `u'' ∈ Y \ {u, u'}` and chase shortest `w₁`-`u''` and `v`-`u''` paths.
  obtain ⟨u'', hu''_mem⟩ := Finset.card_pos.mp (by omega : 0 < #((Y.erase u).erase u'))
  have hu''Y : u'' ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hu''_mem).2).2
  have hw1u'' : (G.distGraph 3).Adj w₁ u'' :=
    ((G.distGraph 3).mem_neighborFinset w₁ u'').mp (mem_inter.mp (hYw1_eq.symm ▸ hu''_mem)).1
  have hw3u'' : (G.distGraph 3).Adj w₃ u'' :=
    ((G.distGraph 3).mem_neighborFinset w₃ u'').mp (mem_inter.mp (hYw3_eq.symm ▸ hu''_mem)).1
  obtain ⟨r, s, hw1r, hrs, hsu'', _, hw1s2, hru''2, _⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hw1u'').2
  have hr_w2 : r = w₂ := by
    have hm : r ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov_w ▸ Finset.mem_univ r
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hrX | hrY) | (rfl | rfl | rfl)
    · by_cases hrv : r = v
      · exact absurd (((G.distGraph 3).mem_neighborFinset v u'').mp hu''Y)
          (not_adj_distGraph_three_of_edist_le_two (hrv ▸ hru''2.le))
      · have hrw2 : (G.distGraph 3).Adj w₂ r := ((G.distGraph 3).mem_neighborFinset w₂ r).mp
          (mem_inter.mp (hXw2_eq.symm ▸ Finset.mem_erase.mpr ⟨hrv, hrX⟩)).1
        exact absurd hrw2 (not_adj_distGraph_three_of_common_adj hw1w2.symm hw1r)
    · exact absurd (((G.distGraph 3).mem_neighborFinset v r).mp hrY)
        (not_adj_distGraph_three_of_common_adj hvw1 hw1r)
    · exact absurd rfl hw1r.ne
    · rfl
    · exact absurd hw3u'' (not_adj_distGraph_three_of_edist_le_two hru''2.le)
  have hw2s : G.Adj w₂ s := hr_w2 ▸ hrs
  have hs_u : s = u := by
    have hm : s ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov_w ▸ Finset.mem_univ s
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hsX | hsY) | (rfl | rfl | rfl)
    · by_cases hsv : s = v
      · exact absurd (((G.distGraph 3).mem_neighborFinset v u'').mp hu''Y)
          (not_adj_distGraph_three_of_adj (hsv ▸ hsu''))
      · have hsw2 : (G.distGraph 3).Adj w₂ s := ((G.distGraph 3).mem_neighborFinset w₂ s).mp
          (mem_inter.mp (hXw2_eq.symm ▸ Finset.mem_erase.mpr ⟨hsv, hsX⟩)).1
        exact absurd hsw2 (not_adj_distGraph_three_of_adj hw2s)
    · have hns : s ∉ (Y.erase u).erase u' := fun h ↦
        not_adj_distGraph_three_of_edist_le_two hw1s2.le
          (((G.distGraph 3).mem_neighborFinset w₁ s).mp (mem_inter.mp (hYw1_eq.symm ▸ h)).1)
      by_cases hsu : s = u
      · exact hsu
      · by_cases hsu' : s = u'
        · exact absurd (hsu' ▸ hw2s) hnw2u'
        · exact absurd (Finset.mem_erase.mpr ⟨hsu', Finset.mem_erase.mpr ⟨hsu, hsY⟩⟩) hns
    · exact absurd hw1s2 (by simp)
    · exact absurd rfl hw2s.ne
    · exact absurd hw3u'' (not_adj_distGraph_three_of_adj hsu'')
  have huu'' : G.Adj u u'' := hs_u ▸ hsu''
  obtain ⟨_, q, _, _, hqu'', _, hvq2, _, _⟩ :=
    exists_path_of_edist_eq_three
      (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v u'').mp hu''Y)).2
  have hm : q ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov_w ▸ Finset.mem_univ q
  simp only [mem_union, mem_insert, mem_singleton] at hm
  rcases hm with (hqX | hqY) | (rfl | rfl | rfl)
  · exact not_adj_distGraph_three_of_common_adj huu'' hqu''.symm
      (((G.distGraph 3).mem_neighborFinset u q).mp hqX)
  · exact not_adj_distGraph_three_of_edist_le_two hvq2.le
      (((G.distGraph 3).mem_neighborFinset v q).mp hqY)
  · exact not_adj_distGraph_three_of_adj hqu'' hw1u''
  · exact not_adj_distGraph_three_of_common_adj hw1w2 hqu'' hw1u''
  · exact not_adj_distGraph_three_of_adj hqu'' hw3u''

private theorem odd_case3_ell_two
    (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hcov_w : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {w₁, w₂, w₃} = Finset.univ)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hX2 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u = {a})
    (hX3 : (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u = {a})
    (ha_not_X1 : a ∉ (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u)
    (hn23 : ¬ (G.distGraph 3).Adj v₂ v₃)
    (hX1_ge : (Fintype.card V - 9) / 2 ≤
      #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u))
    (hvw1 : G.Adj v w₁) (hw1w2 : G.Adj w₁ w₂) (hw2u : G.Adj w₂ u)
    (htrip : ({w₁, w₂, w₃} : Finset V) = {v₁, v₂, v₃})
    (hv'X : v' ∈ (G.distGraph 3).neighborFinset u) (hvv' : G.Adj v v')
    (hnw1v' : ¬ G.Adj w₁ v') (hv'w3 : G.Adj v' w₃)
    (hell2 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 2) : False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hvX : v ∈ X := ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
  obtain ⟨k, hk⟩ := hodd
  have h12_adj : (G.distGraph 3).Adj v₁ v₂ := by
    rw [remEdges_def] at hell2; by_contra h; split_ifs at hell2 <;> first | contradiction | omega
  have h13_adj : (G.distGraph 3).Adj v₁ v₃ := by
    by_contra h
    rw [remEdges_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h12_adj hn),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc h),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hn23)] at hell2
    omega
  have hnw1w2 : ¬ (G.distGraph 3).Adj w₁ w₂ := not_adj_distGraph_three_of_adj hw1w2
  have hw3_v1 : w₃ = v₁ := by
    have h1m : v₁ ∈ ({w₁, w₂, w₃} : Finset V) := htrip.symm ▸ by simp
    have hw1m : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := htrip ▸ by simp
    have hw2m : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := htrip ▸ by simp
    simp only [mem_insert, mem_singleton] at h1m hw1m hw2m
    rcases h1m with h1 | h1 | h1
    · rcases hw2m with h2 | h2 | h2
      · exact absurd (h1.symm.trans h2.symm) hw1w2.ne
      · exact absurd (h1 ▸ h2 ▸ h12_adj) hnw1w2
      · exact absurd (h1 ▸ h2 ▸ h13_adj) hnw1w2
    · rcases hw1m with h2 | h2 | h2
      · exact absurd (h2.trans h1) hw1w2.ne
      · exact absurd (h1 ▸ h2 ▸ h12_adj.symm) hnw1w2
      · exact absurd (h1 ▸ h2 ▸ h13_adj.symm) hnw1w2
    · exact h1.symm
  have hw12_pair : (w₁ = v₂ ∧ w₂ = v₃) ∨ (w₁ = v₃ ∧ w₂ = v₂) := by
    have hw1m : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := htrip ▸ by simp
    have hw2m : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := htrip ▸ by simp
    simp only [mem_insert, mem_singleton] at hw1m hw2m
    rcases hw1m with rfl | rfl | rfl <;> rcases hw2m with rfl | rfl | rfl
    · exact absurd rfl hw1w2.ne
    · exact absurd h12_adj hnw1w2
    · exact absurd h13_adj hnw1w2
    · exact absurd h12_adj.symm hnw1w2
    · exact absurd rfl hw1w2.ne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd h13_adj.symm hnw1w2
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hw1w2.ne
  have hw3w2_H : (G.distGraph 3).Adj w₃ w₂ := by
    rw [hw3_v1]; rcases hw12_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact h13_adj
    · exact h12_adj
  have ha_mem2 : a ∈ (G.distGraph 3).neighborFinset v₂ ∩ X := hX2 ▸ Finset.mem_singleton_self a
  have haX : a ∈ X := (mem_inter.mp ha_mem2).2
  have hw1a : (G.distGraph 3).Adj w₁ a := by
    rcases hw12_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ((G.distGraph 3).mem_neighborFinset w₁ a).mp (mem_inter.mp ha_mem2).1
    · exact ((G.distGraph 3).mem_neighborFinset w₁ a).mp
        (mem_inter.mp (hX3 ▸ Finset.mem_singleton_self a)).1
  have hw2a : (G.distGraph 3).Adj w₂ a := by
    rcases hw12_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ((G.distGraph 3).mem_neighborFinset w₂ a).mp
        (mem_inter.mp (hX3 ▸ Finset.mem_singleton_self a)).1
    · exact ((G.distGraph 3).mem_neighborFinset w₂ a).mp (mem_inter.mp ha_mem2).1
  have hXw1_eq_w2 : (G.distGraph 3).neighborFinset w₁ ∩ X =
      (G.distGraph 3).neighborFinset w₂ ∩ X := by
    rcases hw12_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hX2.trans hX3.symm
    · exact hX3.trans hX2.symm
  have hnv_w3 : ¬ (G.distGraph 3).Adj w₃ v :=
    not_adj_distGraph_three_of_common_adj hv'w3.symm hvv'.symm
  have hnv'_w3 : ¬ (G.distGraph 3).Adj w₃ v' := not_adj_distGraph_three_of_adj hv'w3.symm
  have hna_w3 : ¬ (G.distGraph 3).Adj w₃ a := fun h ↦
    ha_not_X1 (mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₁ a).mpr (hw3_v1 ▸ h), haX⟩)
  have hv_ne_a : v ≠ a := fun heq ↦ not_adj_distGraph_three_of_adj hvw1.symm (heq ▸ hw1a)
  have hv'_ne_a : v' ≠ a := fun heq ↦
    not_adj_distGraph_three_of_common_adj hvw1.symm hvv' (heq ▸ hw1a)
  have hw2_ne_v' : w₂ ≠ v' := fun heq ↦
    Finset.disjoint_left.mp hXV (heq ▸ hv'X) (htrip ▸ by simp)
  have hnw2v'_G : ¬ G.Adj w₂ v' := fun h ↦
    not_adj_distGraph_three_of_common_adj h hv'w3 hw3w2_H.symm
  have hnw2v'_d2 : G.edist w₂ v' ≠ 2 := by
    intro hd2
    obtain ⟨_, _, ⟨z, hw2z, hv'z⟩⟩ := SimpleGraph.edist_eq_two_iff.mp hd2
    have hm : z ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov_w ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hzX | hzY) | (rfl | rfl | rfl)
    · have hzv : z ≠ v := fun heq ↦
        not_adj_distGraph_three_of_common_adj (heq ▸ hw2z).symm hw2u hvu
      have hza : z ≠ a := fun heq ↦ not_adj_distGraph_three_of_adj hw2z (heq ▸ hw2a)
      have hnz_w3 : ¬ (G.distGraph 3).Adj w₃ z :=
        not_adj_distGraph_three_of_common_adj hv'w3.symm hv'z
      have hle := card_inter_le_sub_four (G.distGraph 3) hvX hv'X haX hzX
        hvv'.ne hv_ne_a hzv.symm hv'_ne_a hv'z.ne hza.symm
        hnv_w3 hnv'_w3 hna_w3 hnz_w3
      rw [hw3_v1] at hle; omega
    · exact not_adj_distGraph_three_of_common_adj hvv' hv'z
        (((G.distGraph 3).mem_neighborFinset v z).mp hzY)
    · exact hnw1v' hv'z.symm
    · exact hw2z.ne rfl
    · exact not_adj_distGraph_three_of_adj hw2z hw3w2_H.symm
  have hw2v'_H : (G.distGraph 3).Adj w₂ v' := by
    by_contra hnH
    exact hnw2v'_d2 (edist_eq_two_of_le_three_of_not_adj hw2_ne_v' hnw2v'_G hnH
      (edist_le_three_of_adj_adj_adj hw1w2.symm hvw1.symm hvv'))
  have hv'_in_w1 : v' ∈ (G.distGraph 3).neighborFinset w₁ ∩ X :=
    hXw1_eq_w2.symm ▸ mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset w₂ v').mpr hw2v'_H, hv'X⟩
  exact not_adj_distGraph_three_of_common_adj hvw1.symm hvv'
    (((G.distGraph 3).mem_neighborFinset w₁ v').mp (mem_inter.mp hv'_in_w1).1)

private theorem odd_case3_ell_one
    (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hcov_w : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {w₁, w₂, w₃} = Finset.univ)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (hX2 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u = {a})
    (hX3 : (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u = {a})
    (hX1_card : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u) =
      (Fintype.card V - 7) / 2)
    (hX1_eq : (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u =
      (((G.distGraph 3).neighborFinset u).erase v).erase a)
    (hY23_inter : (Fintype.card V - 7) / 2 ≤
      #(((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v) ∩
        ((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v)))
    (hvw1 : G.Adj v w₁) (hw1w2 : G.Adj w₁ w₂) (hw2u : G.Adj w₂ u)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (htrip : ({w₁, w₂, w₃} : Finset V) = {v₁, v₂, v₃})
    (hnvw3 : ¬ G.Adj v w₃) (hnuw3 : ¬ G.Adj u w₃)
    (hv'X : v' ∈ (G.distGraph 3).neighborFinset u) (hvv' : G.Adj v v')
    (hnw1v' : ¬ G.Adj w₁ v') (hv'w3 : G.Adj v' w₃)
    (hu'Y : u' ∈ (G.distGraph 3).neighborFinset v) (huu' : G.Adj u u')
    (hnw2u' : ¬ G.Adj w₂ u') (hu'w3 : G.Adj u' w₃)
    (hell1 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 1) : False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hvX : v ∈ X := ((G.distGraph 3).mem_neighborFinset u v).mpr
    (((G.distGraph 3).mem_neighborFinset v u).mp huY).symm
  obtain ⟨k, hk⟩ := hodd
  have hY2_ge : (Fintype.card V - 7) / 2 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ Y) :=
    hY23_inter.trans (Finset.card_le_card inter_subset_left)
  have hY3_ge : (Fintype.card V - 7) / 2 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ Y) :=
    hY23_inter.trans (Finset.card_le_card inter_subset_right)
  have hell1_w : remEdges (G.distGraph 3) w₁ w₂ w₃ = 1 :=
    (remEdges_eq_of_triple_eq (G.distGraph 3) hw12 hw13 hw23 htrip).trans hell1
  have hnw1w2_H : ¬ (G.distGraph 3).Adj w₁ w₂ := not_adj_distGraph_three_of_adj hw1w2
  have hnw1w3_G : ¬ G.Adj w₁ w₃ := fun h ↦ by
    have h13_H : ¬ (G.distGraph 3).Adj w₁ w₃ := not_adj_distGraph_three_of_adj h
    have h23_H : ¬ (G.distGraph 3).Adj w₂ w₃ :=
      not_adj_distGraph_three_of_common_adj hw1w2.symm h
    rw [remEdges_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnw1w2_H),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc h13_H),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc h23_H)] at hell1_w
    omega
  have hnw2w3_G : ¬ G.Adj w₂ w₃ := fun h ↦ by
    have h23_H : ¬ (G.distGraph 3).Adj w₂ w₃ := not_adj_distGraph_three_of_adj h
    have h13_H : ¬ (G.distGraph 3).Adj w₁ w₃ := not_adj_distGraph_three_of_common_adj hw1w2 h
    rw [remEdges_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnw1w2_H),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc h13_H),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc h23_H)] at hell1_w
    omega
  have hdisj_d2 : G.edist w₂ w₃ = 2 ∨ G.edist w₁ w₃ = 2 := by
    by_cases h23_H : (G.distGraph 3).Adj w₂ w₃
    · right
      have h13_H : ¬ (G.distGraph 3).Adj w₁ w₃ := by
        intro h
        rw [remEdges_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h23_H hn)] at hell1_w
        omega
      exact edist_eq_two_of_le_three_of_not_adj hw13 hnw1w3_G h13_H
        (edist_le_three_of_adj_adj_adj hvw1.symm hvv' hv'w3)
    · left
      exact edist_eq_two_of_le_three_of_not_adj hw23 hnw2w3_G h23_H
        (edist_le_three_of_adj_adj_adj hw2u huu' hu'w3)
  rcases hdisj_d2 with hd23 | hd13
  · obtain ⟨_, _, ⟨u'', hw2u'', hw3u''⟩⟩ := SimpleGraph.edist_eq_two_iff.mp hd23
    have hu''Y : u'' ∈ Y := by
      have hm : u'' ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov_w ▸ Finset.mem_univ u''
      simp only [mem_union, mem_insert, mem_singleton] at hm
      rcases hm with (hX | hY) | (rfl | rfl | rfl)
      · exact absurd (((G.distGraph 3).mem_neighborFinset u u'').mp hX)
          (not_adj_distGraph_three_of_common_adj hw2u.symm hw2u'')
      · exact hY
      · exact absurd hw3u''.symm hnw1w3_G
      · exact absurd rfl hw2u''.ne
      · exact absurd rfl hw3u''.ne
    have hu_ne_u'' : u ≠ u'' := fun heq ↦ hnuw3 (heq ▸ hw3u''.symm)
    have hu'_ne_u'' : u' ≠ u'' := fun heq ↦ hnw2u' (heq ▸ hw2u'')
    have hYw2_le : #((G.distGraph 3).neighborFinset w₂ ∩ Y) ≤ (Fintype.card V - 9) / 2 := by
      have hle := card_inter_le_sub_three (G.distGraph 3) huY hu'Y hu''Y
        huu'.ne hu_ne_u'' hu'_ne_u'' (not_adj_distGraph_three_of_adj hw2u)
        (not_adj_distGraph_three_of_common_adj hw2u huu') (not_adj_distGraph_three_of_adj hw2u'')
      omega
    have hYw3_le : #((G.distGraph 3).neighborFinset w₃ ∩ Y) ≤ (Fintype.card V - 9) / 2 := by
      have hle := card_inter_le_sub_three (G.distGraph 3) huY hu'Y hu''Y
        huu'.ne hu_ne_u'' hu'_ne_u'' (not_adj_distGraph_three_of_common_adj hu'w3.symm huu'.symm)
        (not_adj_distGraph_three_of_adj hu'w3.symm) (not_adj_distGraph_three_of_adj hw3u'')
      omega
    have hw2m : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := htrip ▸ by simp
    have hw3m : w₃ ∈ ({v₁, v₂, v₃} : Finset V) := htrip ▸ by simp
    simp only [mem_insert, mem_singleton] at hw2m hw3m
    rcases hw2m with rfl | rfl | rfl
    · rcases hw3m with rfl | rfl | rfl
      · exact hw23 rfl
      · omega
      · omega
    · omega
    · omega
  · obtain ⟨_, _, ⟨v'', hw1v'', hw3v''⟩⟩ := SimpleGraph.edist_eq_two_iff.mp hd13
    have hv''X : v'' ∈ X := by
      have hm : v'' ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov_w ▸ Finset.mem_univ v''
      simp only [mem_union, mem_insert, mem_singleton] at hm
      rcases hm with (hX | hY) | (rfl | rfl | rfl)
      · exact hX
      · exact absurd (((G.distGraph 3).mem_neighborFinset v v'').mp hY)
          (not_adj_distGraph_three_of_common_adj hvw1 hw1v'')
      · exact absurd rfl hw1v''.ne
      · exact absurd hw3v''.symm hnw2w3_G
      · exact absurd rfl hw3v''.ne
    have hv_ne_v'' : v ≠ v'' := fun heq ↦ hnvw3 (heq ▸ hw3v''.symm)
    have hv'_ne_v'' : v' ≠ v'' := fun heq ↦ hnw1v' (heq ▸ hw1v'')
    have hXw1_le : #((G.distGraph 3).neighborFinset w₁ ∩ X) ≤ (Fintype.card V - 9) / 2 := by
      have hle := card_inter_le_sub_three (G.distGraph 3) hvX hv'X hv''X
        hvv'.ne hv_ne_v'' hv'_ne_v'' (not_adj_distGraph_three_of_adj hvw1.symm)
        (not_adj_distGraph_three_of_common_adj hvw1.symm hvv')
        (not_adj_distGraph_three_of_adj hw1v'')
      omega
    have hXw3_le : #((G.distGraph 3).neighborFinset w₃ ∩ X) ≤ (Fintype.card V - 9) / 2 := by
      have hle := card_inter_le_sub_three (G.distGraph 3) hvX hv'X hv''X
        hvv'.ne hv_ne_v'' hv'_ne_v'' (not_adj_distGraph_three_of_common_adj hv'w3.symm hvv'.symm)
        (not_adj_distGraph_three_of_adj hv'w3.symm) (not_adj_distGraph_three_of_adj hw3v'')
      omega
    have hv1_w2 : v₁ = w₂ := by
      have h1m : v₁ ∈ ({w₁, w₂, w₃} : Finset V) := htrip.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at h1m
      rcases h1m with rfl | rfl | rfl
      · omega
      · rfl
      · omega
    have hw1a : (G.distGraph 3).Adj w₁ a := by
      have hw1m : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := htrip ▸ by simp
      simp only [mem_insert, mem_singleton] at hw1m
      rcases hw1m with h1 | rfl | rfl
      · exact absurd (h1.trans hv1_w2) hw12
      · exact ((G.distGraph 3).mem_neighborFinset w₁ a).mp
          (mem_inter.mp (hX2 ▸ Finset.mem_singleton_self a)).1
      · exact ((G.distGraph 3).mem_neighborFinset w₁ a).mp
          (mem_inter.mp (hX3 ▸ Finset.mem_singleton_self a)).1
    have hv''_ne_a : v'' ≠ a := fun heq ↦ not_adj_distGraph_three_of_adj hw1v'' (heq ▸ hw1a)
    have hv''_in_X1 : v'' ∈ (G.distGraph 3).neighborFinset v₁ ∩ X := hX1_eq.symm ▸
      Finset.mem_erase.mpr ⟨hv''_ne_a, Finset.mem_erase.mpr ⟨hv_ne_v''.symm, hv''X⟩⟩
    have hw2v'' : (G.distGraph 3).Adj w₂ v'' :=
      hv1_w2 ▸ ((G.distGraph 3).mem_neighborFinset v₁ v'').mp (mem_inter.mp hv''_in_X1).1
    exact not_adj_distGraph_three_of_common_adj hw1w2.symm hw1v'' hw2v''

end OddCase3Subcases

/-! ## Section 3: Main Theorem for Odd Order, Case 3 -/

/-- Case 3 (`Odd n`, `19 ≤ n`, and `|X₃| ≥ 1`): no triangle-free distance-three graph on an odd
number `n ≥ 19` of vertices with at least `⌊(n - 2)² / 4⌋ + 1` edges can admit a canonical
partition with `|X₁| ≥ |X₂| ≥ |X₃| ≥ 1`. -/
theorem odd_case3_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V)
    (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hord12 : #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ≤
      #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u))
    (hord23 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) ≤
      #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u))
    (hX3pos : 1 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u)) :
    False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hvX : v ∈ X := ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
  have hXY := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hXind := neighborFinset_indep_of_cliqueFree_three hcf u
  have hYind := neighborFinset_indep_of_cliqueFree_three hcf v
  have hΔ := max_deg_eq_half_sub_three_of_odd G hn hodd hcf he hmax
  have hYcard : #Y = (Fintype.card V - 3) / 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hpart : #X + #Y + 3 = Fintype.card V := by
    have hc := congrArg Finset.card hcov
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXV, hYV⟩),
      Finset.card_union_of_disjoint hXY, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_pair h23, Finset.card_univ] at hc
    omega
  obtain ⟨k, hk⟩ := hodd
  have hXcard : #X = (Fintype.card V - 3) / 2 := by omega
  have hXdeg : ∀ x ∈ X, (G.distGraph 3).degree x ≤ #Y := fun x _ ↦ by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmax x
  have hYdeg : ∀ y ∈ Y, (G.distGraph 3).degree y ≤ #X := fun y hy ↦ by
    have hle := deg_distGraph_three_le_sub_three_of_mem_N3 G hcf he hy
    have hYv : #Y = (G.distGraph 3).degree v :=
      SimpleGraph.card_neighborFinset_eq_degree (G.distGraph 3) v
    omega
  obtain ⟨hX2_card, hX3_card, hX23_eq⟩ := card_X2_X3_eq_one_and_eq_of_pos G hcf (by omega) he
    hmax huY h12 h13 h23 hXV hYV hcov hord12 hord23 hX3pos
  obtain ⟨a, hX2⟩ := Finset.card_eq_one.mp hX2_card
  have hX3 : (G.distGraph 3).neighborFinset v₃ ∩ X = {a} := hX23_eq.symm.trans hX2
  have ha_mem2 : a ∈ (G.distGraph 3).neighborFinset v₂ ∩ X := hX2 ▸ Finset.mem_singleton_self a
  have ha_mem3 : a ∈ (G.distGraph 3).neighborFinset v₃ ∩ X := hX3 ▸ Finset.mem_singleton_self a
  have haX : a ∈ X := (mem_inter.mp ha_mem2).2
  have hv2a : (G.distGraph 3).Adj v₂ a :=
    ((G.distGraph 3).mem_neighborFinset v₂ a).mp (mem_inter.mp ha_mem2).1
  have hv3a : (G.distGraph 3).Adj v₃ a :=
    ((G.distGraph 3).mem_neighborFinset v₃ a).mp (mem_inter.mp ha_mem3).1
  have hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ Y) = 0 :=
    card_Y1_eq_zero_of_odd_case3 (G.distGraph 3) hcf hn ⟨k, hk⟩ he h12 h13 h23 hXY hXV hYV hcov
      hXind hYind hXcard hYcard hYdeg hX2_card hX3_card
  obtain ⟨w₁, w₂, w₃, hvw1, hw1w2, hw2u, hw12, hw13, hw23, htrip⟩ :=
    exists_shortest_vu_path_in_triple G huY h12 h13 h23 hcov
  have hcov_w : X ∪ Y ∪ {w₁, w₂, w₃} = Finset.univ := by rw [htrip]; exact hcov
  obtain ⟨hnvw3, hnuw3, ⟨v', hv'X, hvv', _, hnw1v', hv'w3⟩,
    ⟨u', hu'Y, huu', _, hnw2u', hu'w3⟩, _, _, _, _, hX_eq_w2, _⟩ :=
    claim_odd2 G hcf hn ⟨k, hk⟩ he huY hXcard hYcard hcov_w hvw1 hw2u
  have hnv_all : ∀ z ∈ ({w₁, w₂, w₃} : Finset V), ¬ (G.distGraph 3).Adj z v := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact not_adj_distGraph_three_of_adj hvw1.symm
    · exact not_adj_distGraph_three_of_common_adj hw1w2.symm hvw1.symm
    · exact not_adj_distGraph_three_of_common_adj hv'w3.symm hvv'.symm
  have ha_ne_v : a ≠ v := fun heq ↦ hnv_all v₂ (htrip.symm ▸ by simp) (heq ▸ hv2a)
  have hX1_sub_v : (G.distGraph 3).neighborFinset v₁ ∩ X ⊆ X.erase v := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnv_all v₁ (htrip.symm ▸ by simp)
      (heq ▸ ((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1),
      (mem_inter.mp hx).2⟩
  have hlarge : (Fintype.card V - 1) / 2 ≤
      #((G.distGraph 3).neighborFinset v₁ ∩ X) + 2 + remEdges (G.distGraph 3) v₁ v₂ v₃ := by
    have hl := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
      (by omega) he (by dsimp only [Y] at hYcard; omega)
    dsimp only [X] at *; omega
  have hell_le := remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  by_cases hell0 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 0
  · have hX1_le : #((G.distGraph 3).neighborFinset v₁ ∩ X) ≤ #X - 1 := by
      have := Finset.card_le_card hX1_sub_v; rw [Finset.card_erase_of_mem hvX] at this; exact this
    have hX1_card : #((G.distGraph 3).neighborFinset v₁ ∩ X) = (Fintype.card V - 5) / 2 := by
      omega
    have hX1_eq : (G.distGraph 3).neighborFinset v₁ ∩ X = X.erase v :=
      Finset.eq_of_subset_of_card_le hX1_sub_v (by rw [Finset.card_erase_of_mem hvX]; omega)
    have hv1_w2 : v₁ = w₂ := hX_eq_w2 v₁ (htrip.symm ▸ by simp) hX1_card
    have ha_mem1 : a ∈ (G.distGraph 3).neighborFinset v₁ ∩ X :=
      hX1_eq.symm ▸ Finset.mem_erase.mpr ⟨ha_ne_v, haX⟩
    have ha_mask : nbhdMask (G.distGraph 3) v₁ v₂ v₃ a = {0, 1, 2} := by
      ext i; fin_cases i <;> rw [mem_nbhdMask]
      · exact iff_of_true
          (((G.distGraph 3).mem_neighborFinset v₁ a).mp (mem_inter.mp ha_mem1).1).symm (by decide)
      · exact iff_of_true hv2a.symm (by decide)
      · exact iff_of_true hv3a.symm (by decide)
    have hY23_inter := card_Y2_inter_Y3_ge_of_odd_case3 (G.distGraph 3) hcf hn ⟨k, hk⟩ he h12 h13
      h23 hXY hXV hYV hcov hXind hYind hXcard hYcard hXdeg hY1z
      (Or.inl ⟨hell0, Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haX, ha_mask⟩⟩⟩)
    exact odd_case3_ell_zero G hn ⟨k, hk⟩ huY h12 h13 h23 hcov_w hYcard (hv1_w2 ▸ hX1_eq) hv1_w2
      hY23_inter hvw1 hw1w2 hw2u hw12 hw13 hw23 htrip hnvw3 hv'X hvv' hv'w3 hu'Y huu' hnw2u' hu'w3
      hell0
  · have hn23 : ¬ (G.distGraph 3).Adj v₂ v₃ :=
      not_adj_of_cliqueFree_three hcf hv2a.symm hv3a.symm
    have ha_not_X1 : a ∉ (G.distGraph 3).neighborFinset v₁ ∩ X := fun ha1 ↦ by
      have hv1a : (G.distGraph 3).Adj v₁ a :=
        ((G.distGraph 3).mem_neighborFinset v₁ a).mp (mem_inter.mp ha1).1
      have hn12 : ¬ (G.distGraph 3).Adj v₁ v₂ :=
        not_adj_of_cliqueFree_three hcf hv1a.symm hv2a.symm
      have hn13 : ¬ (G.distGraph 3).Adj v₁ v₃ :=
        not_adj_of_cliqueFree_three hcf hv1a.symm hv3a.symm
      exact hell0 (by
        rw [remEdges_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn12),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn13),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn23)])
    by_cases hell2 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 2
    · exact odd_case3_ell_two G hn ⟨k, hk⟩ huY hXV hcov_w hXcard hX2 hX3 ha_not_X1 hn23
        (by dsimp only [X] at hlarge; omega) hvw1 hw1w2 hw2u htrip hv'X hvv' hnw1v' hv'w3 hell2
    · have hell1 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 1 := by omega
      have hX1_sub_va : (G.distGraph 3).neighborFinset v₁ ∩ X ⊆ (X.erase v).erase a := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ ha_not_X1 (heq ▸ hx), hX1_sub_v hx⟩
      have hX1_erase_card : #((X.erase v).erase a) = (Fintype.card V - 7) / 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne_v, haX⟩),
          Finset.card_erase_of_mem hvX]; omega
      have hX1_le : #((G.distGraph 3).neighborFinset v₁ ∩ X) ≤ (Fintype.card V - 7) / 2 :=
        hX1_erase_card ▸ Finset.card_le_card hX1_sub_va
      have hX1_card : #((G.distGraph 3).neighborFinset v₁ ∩ X) = (Fintype.card V - 7) / 2 := by
        omega
      have hX1_eq : (G.distGraph 3).neighborFinset v₁ ∩ X = (X.erase v).erase a :=
        Finset.eq_of_subset_of_card_le hX1_sub_va (by omega)
      have ha_mask : nbhdMask (G.distGraph 3) v₁ v₂ v₃ a = {1, 2} := by
        ext i; fin_cases i <;> rw [mem_nbhdMask]
        · refine iff_of_false (fun hadj ↦ ha_not_X1 (mem_inter.mpr
            ⟨((G.distGraph 3).mem_neighborFinset v₁ a).mpr hadj.symm, haX⟩)) (by decide)
        · exact iff_of_true hv2a.symm (by decide)
        · exact iff_of_true hv3a.symm (by decide)
      have hY23_inter := card_Y2_inter_Y3_ge_of_odd_case3 (G.distGraph 3) hcf hn ⟨k, hk⟩ he h12
        h13 h23 hXY hXV hYV hcov hXind hYind hXcard hYcard hXdeg hY1z
        (Or.inr ⟨hell1, Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haX, ha_mask⟩⟩⟩)
      exact odd_case3_ell_one G hn ⟨k, hk⟩ huY hcov_w hXcard hYcard hX2 hX3 hX1_card hX1_eq
        hY23_inter hvw1 hw1w2 hw2u hw12 hw13 hw23 htrip hnvw3 hnuw3 hv'X hvv' hnw1v' hv'w3
        hu'Y huu' hnw2u' hu'w3 hell1

end Papers.arxiv_2604_28060
