module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gülnaz Boruzanlı Ekinci, Csilla Bujtás,
   Didem Gözüpek, Aslıhan Gür, "S-packing chromatic critical paths and cycles",
   arXiv:2604.02267, https://arxiv.org/abs/2604.02267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02267.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.PathCycleSubgraph

/-!
# Cycle Criticality Characterizations and Path/Cycle Packing Preliminaries

Formalization under standard Lean axioms of the known small-sequence cycle criticality
characterizations and the structural halving and parity-rounding lemmas for paths and cycles
from `arXiv:2604.02267`.

## Main declarations

* `thm1_i`, `thm1_ii`, `thm1_iii`, `thm1`: complete characterization of $\chi_S$-critical cycles
  `cycleGraph n` (`3 ≤ n`) for packing sequences in `InS2 1 1`, `InS3 1 2 2`, and
  `InS3Bar2 1 2 3`.
* `lem_path1_i`, `lem_path1_ii`, `lem_path1_ii_halveSeq`: existence of optimal $S$-packing
  colorings of `pathGraph n` assigning color `0` to every even-indexed vertex (`0`-based), and
  the path halving identity $\chi_S(P_n) = \chi_{S'}(P_{\lfloor n/2 \rfloor}) + 1$.
* `lem_path2_i`, `lem_path2_ii`: invariance of $\chi_S(P_n)$ under appending a vertex to an
  even-order path and under odd-ceiling threshold modifications `oddCeilThreshold`.
* `lem_cycle_i`, `lem_cycle_ii`: even-cycle halving upper bound and preservation of
  $\chi_S$-criticality from `cycleGraph (2 * n)` to `cycleGraph n`.

## Source correspondence

Corresponds to Section 1.2 (`\label{thm1}`) and Section 2 (`\label{lem:path1}`,
`\label{eq:path-half}`, `\label{lem:path2}`, `\label{lem:cycle}`) of
`S-critical-A.tex` (`arXiv:2604.02267`, lines 138–255).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 1. Cycle Criticality for Small Packing Sequence Families -/

section KnownCycles

private theorem isSPackingColorable_two_pathGraph (n : ℕ) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : S 1 = 1) : (pathGraph n).IsSPackingColorable S 2 := by
  rw [isSPackingColorable_iff]
  refine ⟨fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [isSPackingColoring_pathGraph_iff]
  intro u v huv heq
  have hval : u.val % 2 = v.val % 2 := Fin.mk.inj heq
  have hlt : u.val < v.val := huv
  have hsub : 2 ≤ v.val - u.val := by omega
  have hmod : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
  rcases hmod with hm | hm <;> simp [hm, h0, h1] <;> omega

private theorem isSPackingColorable_cycleGraph_even_two {n : ℕ} (heven : Even n)
    {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 = 1) :
    (cycleGraph n).IsSPackingColorable S 2 := by
  rw [isSPackingColorable_iff]
  refine ⟨fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [isSPackingColoring_cycleGraph_lt_iff]
  intro u v huv heq
  have hval : u.val % 2 = v.val % 2 := Fin.mk.inj heq
  have hlt : u.val < v.val := huv
  have hu := u.isLt
  have hv := v.isLt
  obtain ⟨m, rfl⟩ := heven
  have hsub1 : 2 ≤ v.val - u.val := by omega
  have hsub2 : 2 ≤ (m + m) - (v.val - u.val) := by omega
  have hmod : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
  rcases hmod with hm | hm <;> simp [hm, h0, h1] <;> omega

private theorem not_isSPackingColorable_cycleGraph_odd_two {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 = 1) :
    ¬ (cycleGraph n).IsSPackingColorable S 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [isSPackingColorable_iff]
  rintro ⟨c, hc⟩
  have H := isSPackingColoring_cycleGraph_iff.mp hc
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hadj : ∀ i : Fin n, c (i + 1) ≠ c i := by
    intro i heq
    have hne : i ≠ i + 1 := by
      intro h
      have hi := i.isLt
      have hv := congrArg Fin.val h
      have hv1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Fin.val_add, hv1] at hv
      by_cases h1lt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1lt] at hv
        omega
      · have hsn : i.val + 1 = n := by omega
        rw [hsn, Nat.mod_self] at hv
        omega
    have hdist := H i (i + 1) hne heq.symm
    have hs1 : S (c i).val = 1 := by
      rcases hfin2 (c i) with hci | hci <;> simp [hci, h0, h1]
    have hle : min (i - (i + 1)).val ((i + 1) - i).val ≤ ((i + 1) - i).val := min_le_right _ _
    have hsub1 : ((i + 1) - i).val = 1 := by
      rw [add_sub_cancel_left]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [hs1] at hdist
    omega
  have hwalk : ∀ k : ℕ, ∀ hk : k < n, (c ⟨k, hk⟩).val = ((c 0).val + k) % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0eq : (⟨0, hk⟩ : Fin n) = 0 := Fin.ext rfl
      have hlt2 := (c 0).isLt
      rw [h0eq]
      omega
    | succ k ih =>
      intro hk1
      have hk : k < n := by omega
      have hsucc : (⟨k, hk⟩ : Fin n) + 1 = ⟨k + 1, hk1⟩ := by
        apply Fin.ext
        rw [Fin.val_add]
        simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hk1]
      have hne : c ⟨k + 1, hk1⟩ ≠ c ⟨k, hk⟩ := hsucc ▸ hadj ⟨k, hk⟩
      have hne_val : (c ⟨k + 1, hk1⟩).val ≠ (c ⟨k, hk⟩).val := Fin.val_injective.ne hne
      have hlt_a := (c ⟨k + 1, hk1⟩).isLt
      have hlt_b := (c ⟨k, hk⟩).isLt
      have ihk := ih hk
      omega
  have hlast : (c ⟨n - 1, by omega⟩).val = (c 0).val := by
    rw [hwalk (n - 1) (by omega)]
    obtain ⟨m, rfl⟩ := hodd
    have hlt2 := (c 0).isLt
    omega
  have hlast_eq : c ⟨n - 1, by omega⟩ = c 0 := Fin.ext hlast
  have hwrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_zero]
    simp [Nat.mod_eq_of_lt (by omega : 1 < n), show n - 1 + 1 = n by omega]
  exact hadj ⟨n - 1, by omega⟩ (by rw [hwrap, hlast_eq])

private theorem not_isSPackingColorable_pathGraph_four_two {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) : ¬ (pathGraph 4).IsSPackingColorable S 2 := by
  rw [isSPackingColorable_iff]
  rintro ⟨c, hc⟩
  have H := isSPackingColoring_pathGraph_iff.mp hc
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hc0 : c 0 = 0 := by
    by_contra hne
    have h01 : c 0 = 1 := (hfin2 (c 0)).resolve_left hne
    have hc1 : c 1 = 0 := by
      by_contra h1ne
      have h11 : c 1 = 1 := (hfin2 (c 1)).resolve_left h1ne
      have hd := H 0 1 (by decide) (by rw [h01, h11])
      rw [h01, Fin.val_one] at hd
      omega
    have hc2 : c 2 = 0 := by
      by_contra h2ne
      have h21 : c 2 = 1 := (hfin2 (c 2)).resolve_left h2ne
      have hd := H 0 2 (by decide) (by rw [h01, h21])
      rw [h01, Fin.val_one] at hd
      omega
    have hd := H 1 2 (by decide) (by rw [hc1, hc2])
    rw [hc1, Fin.val_zero, h0] at hd
    omega
  have hc3 : c 3 = 0 := by
    by_contra hne
    have h31 : c 3 = 1 := (hfin2 (c 3)).resolve_left hne
    have hc1 : c 1 = 0 := by
      by_contra h1ne
      have h11 : c 1 = 1 := (hfin2 (c 1)).resolve_left h1ne
      have hd := H 1 3 (by decide) (by rw [h11, h31])
      rw [h11, Fin.val_one] at hd
      omega
    have hc2 : c 2 = 0 := by
      by_contra h2ne
      have h21 : c 2 = 1 := (hfin2 (c 2)).resolve_left h2ne
      have hd := H 2 3 (by decide) (by rw [h21, h31])
      rw [h21, Fin.val_one] at hd
      omega
    have hd := H 1 2 (by decide) (by rw [hc1, hc2])
    rw [hc1, Fin.val_zero, h0] at hd
    omega
  have hc1 : c 1 = 1 := (hfin2 (c 1)).resolve_left fun h10 ↦ by
    have hd := H 0 1 (by decide) (by rw [hc0, h10])
    rw [hc0, Fin.val_zero, h0] at hd
    omega
  have hc2 : c 2 = 1 := (hfin2 (c 2)).resolve_left fun h20 ↦ by
    have hd := H 2 3 (by decide) (by rw [h20, hc3])
    rw [h20, Fin.val_zero, h0] at hd
    omega
  have hd := H 1 2 (by decide) (by rw [hc1, hc2])
  rw [hc1, Fin.val_one] at hd
  omega

private theorem three_le_spackingChromaticNumber_pathGraph_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {S : PackingSequence} (h0 : S 0 = 1) (h1 : 2 ≤ S 1) :
    (3 : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S := by
  have h4 : (3 : ℕ∞) ≤ (pathGraph 4).spackingChromaticNumber S := by
    change ((3 : ℕ) : ℕ∞) ≤ (pathGraph 4).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm3
    have hm2 : m ≤ 2 := by omega
    exact not_isSPackingColorable_pathGraph_four_two h0 h1 (hm.mono hm2)
  exact le_trans h4 (spackingChromaticNumber_pathGraph_le_of_le hn S)

private def modFourColor (n : ℕ) (i : Fin n) : Fin 3 :=
  if i.val % 4 = 1 then 1 else if i.val % 4 = 3 then 2 else 0

private theorem modFourColor_eq_zero {n : ℕ} {i : Fin n} (h : modFourColor n i = 0) :
    i.val % 2 = 0 := by
  dsimp only [modFourColor] at h
  split_ifs at h <;> first | exact absurd h (by decide) | omega

private theorem modFourColor_eq_one {n : ℕ} {i : Fin n} (h : modFourColor n i = 1) :
    i.val % 4 = 1 := by
  dsimp only [modFourColor] at h
  split_ifs at h with h1 <;> first | exact h1 | exact absurd h (by decide)

private theorem modFourColor_eq_two {n : ℕ} {i : Fin n} (h : modFourColor n i = 2) :
    i.val % 4 = 3 := by
  dsimp only [modFourColor] at h
  split_ifs at h with _ h3 <;> first | exact h3 | exact absurd h (by decide)

private theorem modFourColor_gap {n : ℕ} {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 ≤ 3)
    (h2 : S 2 ≤ 3) {u v : Fin n} (hlt : u < v)
    (heq : modFourColor n u = modFourColor n v) :
    S (modFourColor n u).val < v.val - u.val ∧
      (4 ∣ n → S (modFourColor n u).val < n - (v.val - u.val)) := by
  have hlt_val : u.val < v.val := hlt
  have hv := v.isLt
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hfin3 (modFourColor n u) with hcu | hcu | hcu
  · have hu0 := modFourColor_eq_zero hcu
    have hv0 := modFourColor_eq_zero (heq.symm.trans hcu)
    rw [hcu, Fin.val_zero, h0]
    exact ⟨by omega, fun ⟨q, hq⟩ ↦ by omega⟩
  · have hu1 := modFourColor_eq_one hcu
    have hv1 := modFourColor_eq_one (heq.symm.trans hcu)
    rw [hcu, Fin.val_one]
    exact ⟨by omega, fun ⟨q, hq⟩ ↦ by omega⟩
  · have hu2 := modFourColor_eq_two hcu
    have hv2 := modFourColor_eq_two (heq.symm.trans hcu)
    rw [hcu, Fin.val_two]
    exact ⟨by omega, fun ⟨q, hq⟩ ↦ by omega⟩

private theorem isSPackingColorable_pathGraph_three_of_le_three (n : ℕ) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : S 1 ≤ 3) (h2 : S 2 ≤ 3) :
    (pathGraph n).IsSPackingColorable S 3 :=
  isSPackingColorable_iff.mpr ⟨modFourColor n,
    isSPackingColoring_pathGraph_iff.mpr fun _ _ huv heq ↦
      (modFourColor_gap h0 h1 h2 huv heq).1⟩

private theorem isSPackingColorable_cycleGraph_three_of_four_dvd {n : ℕ} (hdvd : 4 ∣ n)
    {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 ≤ 3) (h2 : S 2 ≤ 3) :
    (cycleGraph n).IsSPackingColorable S 3 :=
  isSPackingColorable_iff.mpr ⟨modFourColor n,
    isSPackingColoring_cycleGraph_lt_iff.mpr fun _ _ huv heq ↦
      lt_min (modFourColor_gap h0 h1 h2 huv heq).1
        ((modFourColor_gap h0 h1 h2 huv heq).2 hdvd)⟩

private theorem not_isSPackingColorable_cycleGraph_five_three {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 2 ≤ S 2) :
    ¬ (cycleGraph 5).IsSPackingColorable S 3 := by
  rw [isSPackingColorable_iff]
  rintro ⟨c, hc⟩
  have H := isSPackingColoring_cycleGraph_iff.mp hc
  have hmin5 : ∀ u v : Fin 5, u ≠ v → min (u - v).val (v - u).val ≤ 2 := by decide
  let A0 : Finset (Fin 5) := Finset.univ.filter (fun x ↦ c x = 0)
  let A1 : Finset (Fin 5) := Finset.univ.filter (fun x ↦ c x = 1)
  let A2 : Finset (Fin 5) := Finset.univ.filter (fun x ↦ c x = 2)
  have hA1 : A1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra hne
    have hcu : c u = 1 := (Finset.mem_filter.mp hu).2
    have hcv : c v = 1 := (Finset.mem_filter.mp hv).2
    have hd := H u v hne (by rw [hcu, hcv])
    rw [hcu, Fin.val_one] at hd
    have hm := hmin5 u v hne
    omega
  have hA2 : A2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra hne
    have hcu : c u = 2 := (Finset.mem_filter.mp hu).2
    have hcv : c v = 2 := (Finset.mem_filter.mp hv).2
    have hd := H u v hne (by rw [hcu, hcv])
    rw [hcu, Fin.val_two] at hd
    have hm := hmin5 u v hne
    omega
  have hdisj : Disjoint A0 (A0.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro y hy0 hyim
    rw [Finset.mem_image] at hyim
    obtain ⟨x, hx0, rfl⟩ := hyim
    have hcx : c x = 0 := (Finset.mem_filter.mp hx0).2
    have hcy : c (x + 1) = 0 := (Finset.mem_filter.mp hy0).2
    have hne : x ≠ x + 1 := by
      intro h
      have h10 : (1 : Fin 5) = 0 := by
        calc (1 : Fin 5) = (x + 1) - x := (add_sub_cancel_left x 1).symm
          _ = x - x := by rw [← h]
          _ = 0 := sub_self x
      exact absurd h10 (by decide)
    have hd := H x (x + 1) hne (by rw [hcx, hcy])
    have hle : min (x - (x + 1)).val ((x + 1) - x).val ≤ ((x + 1) - x).val := min_le_right _ _
    have h1v : ((x + 1) - x).val = 1 := by
      rw [add_sub_cancel_left]
      decide
    rw [hcx, Fin.val_zero, h0] at hd
    omega
  have hA0 : A0.card ≤ 2 := by
    have him : (A0.image (· + 1)).card = A0.card :=
      Finset.card_image_of_injective A0 (add_left_injective 1)
    have hle5 : (A0 ∪ A0.image (· + 1)).card ≤ 5 := by
      calc (A0 ∪ A0.image (· + 1)).card ≤ (Finset.univ : Finset (Fin 5)).card :=
            Finset.card_le_univ _
        _ = 5 := by decide
    rw [Finset.card_union_of_disjoint hdisj, him] at hle5
    omega
  have hcov : (Finset.univ : Finset (Fin 5)) ⊆ A0 ∪ A1 ∪ A2 := by
    intro x _
    simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt := (c x).isLt
    have hcases : (c x).val = 0 ∨ (c x).val = 1 ∨ (c x).val = 2 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (Or.inl (Fin.ext h))
    · exact Or.inl (Or.inr (Fin.ext h))
    · exact Or.inr (Fin.ext h)
  have h5 : 5 ≤ A0.card + A1.card + A2.card := by
    calc 5 = (Finset.univ : Finset (Fin 5)).card := by decide
      _ ≤ (A0 ∪ A1 ∪ A2).card := Finset.card_le_card hcov
      _ ≤ (A0 ∪ A1).card + A2.card := Finset.card_union_le _ _
      _ ≤ A0.card + A1.card + A2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

private theorem isSPackingColorable_cycleGraph_three_of_six_le {n : ℕ} (hn : 6 ≤ n)
    {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 = 2) (h2 : S 2 = 2) :
    (cycleGraph n).IsSPackingColorable S 3 := by
  rw [isSPackingColorable_iff]
  let b : ℕ := n % 3
  let a : ℕ := (n - 4 * b) / 3
  have hb_lt : b < 3 := Nat.mod_lt n (by decide)
  have hb_le : 4 * b ≤ n := by omega
  have hdiv : (n - 4 * b) % 3 = 0 := by omega
  have hab : 3 * a + 4 * b = n := by omega
  let c : Fin n → Fin 3 := fun i ↦
    if i.val < 3 * a then
      if i.val % 3 = 0 then 0 else if i.val % 3 = 1 then 1 else 2
    else
      let j := i.val - 3 * a
      if j % 4 = 1 then 1 else if j % 4 = 3 then 2 else 0
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hc0_spec : ∀ x : Fin n, c x = 0 →
      ((x.val < 3 * a ∧ x.val % 3 = 0) ∨ (3 * a ≤ x.val ∧ (x.val - 3 * a) % 2 = 0)) ∧
        x.val ≠ n - 1 := by
    intro x hx
    have hxn := x.isLt
    dsimp only [c] at hx
    split_ifs at hx
    all_goals
      first
      | exact absurd hx (by decide)
      | exact ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩
      | exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
  have hc1_spec : ∀ x : Fin n, c x = 1 →
      ((x.val < 3 * a ∧ x.val % 3 = 1) ∨ (3 * a ≤ x.val ∧ (x.val - 3 * a) % 4 = 1)) ∧
        1 ≤ x.val ∧ x.val ≤ n - 2 := by
    intro x hx
    have hxn := x.isLt
    dsimp only [c] at hx
    split_ifs at hx
    all_goals
      first
      | exact absurd hx (by decide)
      | exact ⟨Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
      | exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
  have hc2_spec : ∀ x : Fin n, c x = 2 →
      ((x.val < 3 * a ∧ x.val % 3 = 2) ∨ (3 * a ≤ x.val ∧ (x.val - 3 * a) % 4 = 3)) ∧
        2 ≤ x.val ∧ x.val ≤ n - 1 := by
    intro x hx
    have hxn := x.isLt
    dsimp only [c] at hx
    split_ifs at hx
    all_goals
      first
      | exact absurd hx (by decide)
      | exact ⟨Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
      | exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
  refine ⟨c, isSPackingColoring_cycleGraph_lt_iff.mpr fun u v huv heq ↦ ?_⟩
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  have hlt : u.val < v.val := huv
  rcases hfin3 (c u) with hcu | hcu | hcu
  · have hcv : c v = 0 := heq.symm.trans hcu
    obtain ⟨hu_mod, _⟩ := hc0_spec u hcu
    obtain ⟨hv_mod, hv_ne⟩ := hc0_spec v hcv
    rw [hcu, Fin.val_zero, h0]
    rcases hu_mod with ⟨hu_l, hu_m⟩ | ⟨hu_r, hu_m⟩ <;>
      rcases hv_mod with ⟨hv_l, hv_m⟩ | ⟨hv_r, hv_m⟩ <;> omega
  · have hcv : c v = 1 := heq.symm.trans hcu
    obtain ⟨hu_mod, hu_ge, _⟩ := hc1_spec u hcu
    obtain ⟨hv_mod, _, hv_le⟩ := hc1_spec v hcv
    rw [hcu, Fin.val_one, h1]
    rcases hu_mod with ⟨hu_l, hu_m⟩ | ⟨hu_r, hu_m⟩ <;>
      rcases hv_mod with ⟨hv_l, hv_m⟩ | ⟨hv_r, hv_m⟩ <;> omega
  · have hcv : c v = 2 := heq.symm.trans hcu
    obtain ⟨hu_mod, hu_ge, _⟩ := hc2_spec u hcu
    obtain ⟨hv_mod, _, hv_le⟩ := hc2_spec v hcv
    rw [hcu, Fin.val_two, h2]
    rcases hu_mod with ⟨hu_l, hu_m⟩ | ⟨hu_r, hu_m⟩ <;>
      rcases hv_mod with ⟨hv_l, hv_m⟩ | ⟨hv_r, hv_m⟩ <;> omega

private def modFin {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k hn⟩

private theorem cycleGraph_three_color_zero_shift_false {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (hndvd : ¬ (4 ∣ n)) (c : Fin n → Fin 3) (hc0 : c 0 = 0)
    (hadj : ∀ i : Fin n, c i ≠ c (i + 1))
    (halt : ∀ i : Fin n, c i = 0 ∨ c (i + 1) = 0)
    (hstep2 : ∀ i : Fin n, c i ≠ 0 → c i ≠ c (i + 1 + 1)) :
    False := by
  have hn0_pos : 0 < n := by omega
  have hcast_succ : ∀ k : ℕ, modFin hn0_pos k + 1 = modFin hn0_pos (k + 1) := by
    intro k
    apply Fin.ext
    rw [Fin.val_add]
    simp [modFin, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_mod]
  have h0_iff : ∀ k : ℕ, c (modFin hn0_pos k) = 0 ↔ k % 2 = 0 := by
    intro k
    induction k with
    | zero =>
      have hz : modFin hn0_pos 0 = 0 := Fin.ext (Nat.zero_mod n)
      simp [hz, hc0]
    | succ k ih =>
      rw [← hcast_succ k]
      constructor
      · intro hk1
        have hk_ne : c (modFin hn0_pos k) ≠ 0 := by
          intro hk0
          exact hadj (modFin hn0_pos k) (by rw [hk0, hk1])
        have hodd : k % 2 ≠ 0 := fun h ↦ hk_ne (ih.mpr h)
        omega
      · intro hmod
        have hodd : k % 2 ≠ 0 := by omega
        have hk_ne : c (modFin hn0_pos k) ≠ 0 := fun h ↦ hodd (ih.mp h)
        rcases halt (modFin hn0_pos k) with hk0 | hk1
        · exact absurd hk0 hk_ne
        · exact hk1
  have hn_even : n % 2 = 0 := by
    have hn0 : modFin hn0_pos n = 0 := Fin.ext (Nat.mod_self n)
    exact (h0_iff n).mp (by rw [hn0, hc0])
  have h1_mod : modFin hn0_pos 1 = 1 := by
    apply Fin.ext
    simp [modFin]
  have h1_iff : ∀ m : ℕ, c (modFin hn0_pos (2 * m + 1)) = c 1 ↔ m % 2 = 0 := by
    intro m
    induction m with
    | zero =>
      simp [h1_mod]
    | succ m ih =>
      have hm_nz : c (modFin hn0_pos (2 * m + 1)) ≠ 0 := by
        rw [ne_eq, h0_iff]
        omega
      have hm1_nz : c (modFin hn0_pos (2 * (m + 1) + 1)) ≠ 0 := by
        rw [ne_eq, h0_iff]
        omega
      have h1_nz : c 1 ≠ 0 := by
        have h := h0_iff 1
        rw [h1_mod] at h
        simpa using h
      have hadd2 : modFin hn0_pos (2 * (m + 1) + 1) = modFin hn0_pos (2 * m + 1) + 1 + 1 := by
        rw [hcast_succ, hcast_succ, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega]
      have hne : c (modFin hn0_pos (2 * m + 1)) ≠ c (modFin hn0_pos (2 * (m + 1) + 1)) := by
        rw [hadd2]
        exact hstep2 _ hm_nz
      have hx := (c (modFin hn0_pos (2 * m + 1))).isLt
      have hy := (c (modFin hn0_pos (2 * (m + 1) + 1))).isLt
      have hz := (c 1).isLt
      have hxv : (c (modFin hn0_pos (2 * m + 1))).val ≠ 0 := fun h ↦ hm_nz (Fin.ext h)
      have hyv : (c (modFin hn0_pos (2 * (m + 1) + 1))).val ≠ 0 := fun h ↦ hm1_nz (Fin.ext h)
      have hzv : (c 1).val ≠ 0 := fun h ↦ h1_nz (Fin.ext h)
      have hne_v : (c (modFin hn0_pos (2 * m + 1))).val ≠
          (c (modFin hn0_pos (2 * (m + 1) + 1))).val :=
        Fin.val_injective.ne hne
      have heq_v1 : c (modFin hn0_pos (2 * (m + 1) + 1)) = c 1 ↔
          (c (modFin hn0_pos (2 * (m + 1) + 1))).val = (c 1).val :=
        ⟨congrArg Fin.val, Fin.ext⟩
      have heq_v2 : c (modFin hn0_pos (2 * m + 1)) = c 1 ↔
          (c (modFin hn0_pos (2 * m + 1))).val = (c 1).val :=
        ⟨congrArg Fin.val, Fin.ext⟩
      rw [heq_v1]
      rw [heq_v2] at ih
      omega
  have hwrap : modFin hn0_pos (2 * (n / 2) + 1) = 1 := by
    apply Fin.ext
    have heq : 2 * (n / 2) + 1 = n + 1 := by omega
    simp [modFin, heq]
  have hhalf : (n / 2) % 2 = 0 := (h1_iff (n / 2)).mp (by rw [hwrap])
  apply hndvd
  omega

private theorem not_isSPackingColorable_cycleGraph_three_of_not_four_dvd {n : ℕ} (hn : 6 ≤ n)
    (hndvd : ¬ (4 ∣ n)) {S : PackingSequence} (h1 : 2 ≤ S 1) (h2 : S 2 = 3) :
    ¬ (cycleGraph n).IsSPackingColorable S 3 := by
  have : NeZero n := ⟨by omega⟩
  have hn0_pos : 0 < n := by omega
  rw [isSPackingColorable_iff]
  rintro ⟨c, hc⟩
  have H := isSPackingColoring_cycleGraph_iff.mp hc
  have hstep : ∀ u : Fin n, ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
      c u = c (u + modFin hn0_pos d) → S (c u).val < d := by
    intro u d hd1 hd3 heq
    have hd_val : (modFin hn0_pos d).val = d := Nat.mod_eq_of_lt (by omega)
    have hne : u ≠ u + modFin hn0_pos d := by
      intro h
      have hd0 : modFin hn0_pos d = 0 := by
        calc modFin hn0_pos d = (u + modFin hn0_pos d) - u := (add_sub_cancel_left u _).symm
          _ = u - u := by rw [← h]
          _ = 0 := sub_self u
      have hv := congrArg Fin.val hd0
      rw [hd_val, Fin.val_zero] at hv
      omega
    have hdist := H u (u + modFin hn0_pos d) hne heq
    have hle : min (u - (u + modFin hn0_pos d)).val ((u + modFin hn0_pos d) - u).val ≤ d := by
      calc min (u - (u + modFin hn0_pos d)).val ((u + modFin hn0_pos d) - u).val
          ≤ ((u + modFin hn0_pos d) - u).val := min_le_right _ _
        _ = (modFin hn0_pos d).val := by rw [add_sub_cancel_left]
        _ = d := hd_val
    omega
  have hadj : ∀ i : Fin n, c i ≠ c (i + 1) := by
    intro i heq
    have h1eq : modFin hn0_pos 1 = 1 := Fin.ext (by simp [modFin])
    have heq' : c i = c (i + modFin hn0_pos 1) := by
      rw [h1eq]
      exact heq
    have := hstep i 1 le_rfl (by decide) heq'
    have := S.pos_apply (c i).val
    omega
  have hstep2 : ∀ i : Fin n, c i ≠ 0 → c i ≠ c (i + 1 + 1) := by
    intro i hnz heq
    have h2eq : modFin hn0_pos 2 = 1 + 1 := by
      apply Fin.ext
      rw [Fin.val_add]
      simp [modFin, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]
    have heq' : c i = c (i + modFin hn0_pos 2) := by
      rw [h2eq, ← add_assoc]
      exact heq
    have hlt := hstep i 2 (by decide) (by decide) heq'
    have hcv := (c i).isLt
    have hne0 : (c i).val ≠ 0 := fun h ↦ hnz (Fin.ext h)
    have hcases : (c i).val = 1 ∨ (c i).val = 2 := by omega
    rcases hcases with h | h <;> rw [h] at hlt <;> omega
  have hstep3 : ∀ i : Fin n, c i = 2 → c (i + 1 + 1 + 1) ≠ 2 := by
    intro i hi heq
    have h3eq : modFin hn0_pos 3 = 1 + 1 + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add]
      simp [modFin, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 3 < n)]
    have heq' : c i = c (i + modFin hn0_pos 3) := by
      rw [h3eq, ← add_assoc, ← add_assoc, hi, heq]
    have hlt := hstep i 3 (by decide) le_rfl heq'
    rw [hi, Fin.val_two, h2] at hlt
    omega
  have halt : ∀ i : Fin n, c i = 0 ∨ c (i + 1) = 0 := by
    intro i
    by_contra! hboth
    obtain ⟨hi_nz, hi1_nz⟩ := hboth
    have hne := hadj i
    have hi_cases : c i = 1 ∨ c i = 2 := by
      have hlt := (c i).isLt
      have hne0 : (c i).val ≠ 0 := fun h ↦ hi_nz (Fin.ext h)
      have hcases : (c i).val = 1 ∨ (c i).val = 2 := by omega
      rcases hcases with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    have hi1_cases : c (i + 1) = 1 ∨ c (i + 1) = 2 := by
      have hlt := (c (i + 1)).isLt
      have hne0 : (c (i + 1)).val ≠ 0 := fun h ↦ hi1_nz (Fin.ext h)
      have hcases : (c (i + 1)).val = 1 ∨ (c (i + 1)).val = 2 := by omega
      rcases hcases with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    rcases hi_cases with hi1 | hi2 <;> rcases hi1_cases with hi11 | hi12
    · exact hne (by rw [hi1, hi11])
    · have him1_0 : c (i - 1) = 0 := by
        have hne1 : c (i - 1) ≠ 1 := by
          intro h
          exact hadj (i - 1) (by rw [sub_add_cancel, h, hi1])
        have hne2 : c (i - 1) ≠ 2 := by
          intro h
          have hd := hstep2 (i - 1) (by rw [h]; decide)
          rw [sub_add_cancel] at hd
          exact hd (by rw [h, hi12])
        have hlt := (c (i - 1)).isLt
        have hcases : (c (i - 1)).val = 0 ∨ (c (i - 1)).val = 1 ∨ (c (i - 1)).val = 2 := by omega
        rcases hcases with h | h | h
        · exact Fin.ext h
        · exact absurd (Fin.ext h) hne1
        · exact absurd (Fin.ext h) hne2
      have hne0 : c (i - 1 - 1) ≠ 0 := by
        intro h
        have hd := hadj (i - 1 - 1)
        rw [sub_add_cancel] at hd
        exact hd (by rw [h, him1_0])
      have hne1 : c (i - 1 - 1) ≠ 1 := by
        intro h
        have hd := hstep2 (i - 1 - 1) (by rw [h]; decide)
        rw [sub_add_cancel, sub_add_cancel] at hd
        exact hd (by rw [h, hi1])
      have hne2 : c (i - 1 - 1) ≠ 2 := by
        intro h
        have hd := hstep3 (i - 1 - 1) h
        rw [sub_add_cancel, sub_add_cancel] at hd
        exact hd hi12
      have hlt := (c (i - 1 - 1)).isLt
      have hcases : (c (i - 1 - 1)).val = 0 ∨ (c (i - 1 - 1)).val = 1 ∨
          (c (i - 1 - 1)).val = 2 := by omega
      rcases hcases with h | h | h
      · exact hne0 (Fin.ext h)
      · exact hne1 (Fin.ext h)
      · exact hne2 (Fin.ext h)
    · have hi2_0 : c (i + 1 + 1) = 0 := by
        have hne1 : c (i + 1 + 1) ≠ 1 := by
          intro h
          exact hadj (i + 1) (by rw [hi11, h])
        have hne2 : c (i + 1 + 1) ≠ 2 := by
          intro h
          exact hstep2 i (by rw [hi2]; decide) (by rw [hi2, h])
        have hlt := (c (i + 1 + 1)).isLt
        have hcases : (c (i + 1 + 1)).val = 0 ∨ (c (i + 1 + 1)).val = 1 ∨
            (c (i + 1 + 1)).val = 2 := by omega
        rcases hcases with h | h | h
        · exact Fin.ext h
        · exact absurd (Fin.ext h) hne1
        · exact absurd (Fin.ext h) hne2
      have hne0 : c (i + 1 + 1 + 1) ≠ 0 := by
        intro h
        exact hadj (i + 1 + 1) (by rw [hi2_0, h])
      have hne1 : c (i + 1 + 1 + 1) ≠ 1 := by
        intro h
        exact hstep2 (i + 1) (by rw [hi11]; decide) (by rw [hi11, h])
      have hne2 : c (i + 1 + 1 + 1) ≠ 2 := hstep3 i hi2
      have hlt := (c (i + 1 + 1 + 1)).isLt
      have hcases : (c (i + 1 + 1 + 1)).val = 0 ∨ (c (i + 1 + 1 + 1)).val = 1 ∨
          (c (i + 1 + 1 + 1)).val = 2 := by omega
      rcases hcases with h | h | h
      · exact hne0 (Fin.ext h)
      · exact hne1 (Fin.ext h)
      · exact hne2 (Fin.ext h)
    · exact hne (by rw [hi2, hi12])
  by_cases hc0 : c 0 = 0
  · exact cycleGraph_three_color_zero_shift_false hn hndvd c hc0 hadj halt hstep2
  · have hc1 : c 1 = 0 := by
      rcases halt 0 with h | h
      · exact absurd h hc0
      · simpa using h
    refine cycleGraph_three_color_zero_shift_false hn hndvd (fun i ↦ c (i + 1)) ?_
      (fun i ↦ ?_) (fun i ↦ ?_) (fun i hi ↦ ?_)
    · simpa using hc1
    · exact hadj (i + 1)
    · exact halt (i + 1)
    · exact hstep2 (i + 1) hi

/-- Characterization of $\chi_S$-critical cycles for `S ∈ InS2 1 1`: `cycleGraph n` (`3 ≤ n`) is
$\chi_S$-critical if and only if `n` is odd. -/
theorem thm1_i {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS2 1 1 S) :
    (cycleGraph n).IsSPackingCritical S ↔ Odd n := by
  rw [inS2_iff] at hS
  obtain ⟨h0, h1⟩ := hS
  rw [isSPackingCritical_cycleGraph_iff hn S]
  have hpath_le : (pathGraph n).spackingChromaticNumber S ≤ 2 :=
    spackingChromaticNumber_le_of_isSPackingColorable
      (isSPackingColorable_two_pathGraph n h0 h1)
  have hpath_ge : (2 : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S := by
    have h2 : (pathGraph 2).spackingChromaticNumber S = 2 :=
      spackingChromaticNumber_pathGraph_two S
    calc (2 : ℕ∞) = (pathGraph 2).spackingChromaticNumber S := h2.symm
      _ ≤ (pathGraph n).spackingChromaticNumber S :=
        spackingChromaticNumber_pathGraph_le_of_le (by omega) S
  have hpath_eq : (pathGraph n).spackingChromaticNumber S = 2 := le_antisymm hpath_le hpath_ge
  rw [hpath_eq]
  constructor
  · intro hlt
    by_contra hnot_odd
    have heven : Even n := Nat.not_odd_iff_even.mp hnot_odd
    have hcyc_le : (cycleGraph n).spackingChromaticNumber S ≤ 2 :=
      spackingChromaticNumber_le_of_isSPackingColorable
        (isSPackingColorable_cycleGraph_even_two heven h0 h1)
    exact absurd (lt_of_lt_of_le hlt hcyc_le) (lt_irrefl _)
  · intro hodd
    by_contra! hcyc_le
    have hcol : (cycleGraph n).IsSPackingColorable S 2 :=
      spackingChromaticNumber_le_iff.mp hcyc_le
    exact not_isSPackingColorable_cycleGraph_odd_two hn hodd h0 h1 hcol

/-- Characterization of $\chi_S$-critical cycles for `S ∈ InS3 1 2 2`: `cycleGraph n` (`3 ≤ n`) is
$\chi_S$-critical if and only if `n = 3 ∨ n = 5`. -/
theorem thm1_ii {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS3 1 2 2 S) :
    (cycleGraph n).IsSPackingCritical S ↔ n = 3 ∨ n = 5 := by
  rw [inS3_iff] at hS
  obtain ⟨h0, h1, h2⟩ := hS
  by_cases hn3 : n = 3
  · subst hn3
    simp [isSPackingCritical_cycleGraph_three_iff, h0]
  · have hn4 : 4 ≤ n := by omega
    have hpath_ge : (3 : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S :=
      three_le_spackingChromaticNumber_pathGraph_of_four_le hn4 h0 (by omega)
    have hpath_le : (pathGraph n).spackingChromaticNumber S ≤ 3 :=
      spackingChromaticNumber_le_of_isSPackingColorable
        (isSPackingColorable_pathGraph_three_of_le_three n h0 (by omega) (by omega))
    have hpath_eq : (pathGraph n).spackingChromaticNumber S = 3 := le_antisymm hpath_le hpath_ge
    rw [isSPackingCritical_cycleGraph_iff hn S, hpath_eq]
    by_cases hn4' : n = 4
    · subst hn4'
      have hcyc_le : (cycleGraph 4).spackingChromaticNumber S ≤ 3 :=
        spackingChromaticNumber_le_of_isSPackingColorable
          (isSPackingColorable_cycleGraph_three_of_four_dvd (by decide) h0 (by omega) (by omega))
      constructor
      · intro hlt
        exact absurd (lt_of_lt_of_le hlt hcyc_le) (lt_irrefl _)
      · rintro (h | h) <;> omega
    · by_cases hn5 : n = 5
      · subst hn5
        constructor
        · intro _
          exact Or.inr rfl
        · intro _
          by_contra! hle
          exact not_isSPackingColorable_cycleGraph_five_three h0 (by omega) (by omega)
            (spackingChromaticNumber_le_iff.mp hle)
      · have hn6 : 6 ≤ n := by omega
        have hcyc_le : (cycleGraph n).spackingChromaticNumber S ≤ 3 :=
          spackingChromaticNumber_le_of_isSPackingColorable
            (isSPackingColorable_cycleGraph_three_of_six_le hn6 h0 h1 h2)
        constructor
        · intro hlt
          exact absurd (lt_of_lt_of_le hlt hcyc_le) (lt_irrefl _)
        · rintro (h | h) <;> omega

/-- Characterization of $\chi_S$-critical cycles for `S ∈ InS3Bar2 1 2 3`: `cycleGraph n`
(`3 ≤ n`) is $\chi_S$-critical if and only if `¬ (4 ∣ n)`. -/
theorem thm1_iii {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS3Bar2 1 2 3 S) :
    (cycleGraph n).IsSPackingCritical S ↔ ¬ (4 ∣ n) := by
  rw [inS3Bar2_iff] at hS
  obtain ⟨h0, h1a, h1b, h2⟩ := hS
  by_cases hn3 : n = 3
  · subst hn3
    simp [isSPackingCritical_cycleGraph_three_iff, h0]
  · have hn4 : 4 ≤ n := by omega
    have hpath_ge : (3 : ℕ∞) ≤ (pathGraph n).spackingChromaticNumber S :=
      three_le_spackingChromaticNumber_pathGraph_of_four_le hn4 h0 h1a
    have hpath_le : (pathGraph n).spackingChromaticNumber S ≤ 3 :=
      spackingChromaticNumber_le_of_isSPackingColorable
        (isSPackingColorable_pathGraph_three_of_le_three n h0 h1b (by omega))
    have hpath_eq : (pathGraph n).spackingChromaticNumber S = 3 := le_antisymm hpath_le hpath_ge
    rw [isSPackingCritical_cycleGraph_iff hn S, hpath_eq]
    constructor
    · intro hlt hdvd
      have hcyc_le : (cycleGraph n).spackingChromaticNumber S ≤ 3 :=
        spackingChromaticNumber_le_of_isSPackingColorable
          (isSPackingColorable_cycleGraph_three_of_four_dvd hdvd h0 h1b (by omega))
      exact absurd (lt_of_lt_of_le hlt hcyc_le) (lt_irrefl _)
    · intro hndvd
      by_contra! hcyc_le
      have hcol := spackingChromaticNumber_le_iff.mp hcyc_le
      by_cases hn5 : n = 5
      · subst hn5
        exact not_isSPackingColorable_cycleGraph_five_three h0 h1a (by omega) hcol
      · have hn4' : n ≠ 4 := fun h ↦ hndvd (by rw [h])
        have hn6 : 6 ≤ n := by omega
        exact not_isSPackingColorable_cycleGraph_three_of_not_four_dvd hn6 hndvd h1a h2 hcol

/-- Bundled characterization of $\chi_S$-critical cycles `cycleGraph n` (`3 ≤ n`) for the
sequence classes `InS2 1 1`, `InS3 1 2 2`, and `InS3Bar2 1 2 3`. -/
theorem thm1 {n : ℕ} (hn : 3 ≤ n) :
    (∀ {S : PackingSequence}, InS2 1 1 S → ((cycleGraph n).IsSPackingCritical S ↔ Odd n)) ∧
      (∀ {S : PackingSequence}, InS3 1 2 2 S →
        ((cycleGraph n).IsSPackingCritical S ↔ n = 3 ∨ n = 5)) ∧
      (∀ {S : PackingSequence}, InS3Bar2 1 2 3 S →
        ((cycleGraph n).IsSPackingCritical S ↔ ¬ (4 ∣ n))) :=
  ⟨fun hS ↦ thm1_i hn hS, fun hS ↦ thm1_ii hn hS, fun hS ↦ thm1_iii hn hS⟩

end KnownCycles

/-! ### 2. Path Halving and Parity-Rounding Lemmas -/

section PathLemmas

private theorem length_le_filter_ne_zero_of_isSPackingColoring {n k : ℕ} {S : PackingSequence}
    (h0 : S 0 = 1) {c₀ : Fin n → Fin k} (hc₀ : (pathGraph n).IsSPackingColoring S c₀) :
    n / 2 ≤ ((List.finRange n).filter (fun i ↦ (c₀ i).val ≠ 0)).length := by
  let idxs := (List.finRange n).filter (fun i ↦ (c₀ i).val ≠ 0)
  have hcol := isSPackingColoring_pathGraph_iff.mp hc₀
  let f : Fin (n / 2) → Fin n := fun m ↦
    if (c₀ ⟨2 * m.val, by have := m.isLt; omega⟩).val ≠ 0
    then ⟨2 * m.val, by have := m.isLt; omega⟩
    else ⟨2 * m.val + 1, by have := m.isLt; omega⟩
  have hf_mem : ∀ m : Fin (n / 2), f m ∈ idxs := by
    intro m
    have hm_lt := m.isLt
    dsimp only [idxs, f]
    rw [List.mem_filter]
    refine ⟨List.mem_finRange _, ?_⟩
    split_ifs with hm
    · simpa using hm
    · simp only [decide_eq_true_eq]
      intro hzero
      have hz0 : c₀ ⟨2 * m.val, by omega⟩ = c₀ ⟨2 * m.val + 1, by omega⟩ :=
        Fin.ext (by omega)
      have hlt : (⟨2 * m.val, by omega⟩ : Fin n) < ⟨2 * m.val + 1, by omega⟩ := by
        rw [Fin.lt_def]
        dsimp only
        omega
      have hd := hcol _ _ hlt hz0
      dsimp only at hd
      have hcz : (c₀ ⟨2 * m.val, by omega⟩).val = 0 := by omega
      rw [hcz, h0] at hd
      omega
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    have hm₁ := m₁.isLt
    have hm₂ := m₂.isLt
    have hv := congrArg (fun x : Fin n ↦ x.val / 2) heq
    dsimp only [f] at hv
    split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
  let L := (List.finRange (n / 2)).map f
  have hnodup : L.Nodup := (List.nodup_finRange (n / 2)).map hf_inj
  have hsub : L ⊆ idxs := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨m, _, rfl⟩ := hx
    exact hf_mem m
  calc n / 2 = (List.finRange (n / 2)).length := (List.length_finRange).symm
    _ = L.length := (List.length_map _).symm
    _ ≤ idxs.length := hnodup.length_le_of_subset hsub

private theorem gap_le_two_of_filter_ne_zero {n k : ℕ} {S : PackingSequence} (h0 : S 0 = 1)
    {c₀ : Fin n → Fin k} (hc₀ : (pathGraph n).IsSPackingColoring S c₀) :
    let idxs := (List.finRange n).filter (fun i ↦ (c₀ i).val ≠ 0)
    ∀ p q : ℕ, (hpq : p ≤ q) → (hq : q < idxs.length) →
      (idxs[q]).val - (idxs[p]'(Nat.lt_of_le_of_lt hpq hq)).val ≤ 2 * (q - p) := by
  intro idxs
  have hpair : idxs.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter (fun i ↦ (c₀ i).val ≠ 0)
  have hstep : ∀ t : ℕ, ∀ ht : t + 1 < idxs.length,
      (idxs[t + 1]).val ≤ (idxs[t]'(by omega)).val + 2 := by
    intro t ht
    by_contra! hgt
    have ha := (idxs[t]'(by omega)).isLt
    have hb := (idxs[t + 1]).isLt
    let x₁ : Fin n := ⟨(idxs[t]'(by omega)).val + 1, by omega⟩
    let x₂ : Fin n := ⟨(idxs[t]'(by omega)).val + 2, by omega⟩
    have hnot_mem : ∀ x : Fin n,
        idxs[t]'(by omega) < x → x < idxs[t + 1] → x ∉ idxs := by
      intro x hx1 hx2 hx_mem
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx_mem
      rcases Nat.lt_or_ge s (t + 1) with hst | hts
      · have hst' : s ≤ t := by omega
        rcases Nat.eq_or_lt_of_le hst' with rfl | hlt_st
        · exact (lt_irrefl _) hx1
        · have hlt := List.pairwise_iff_getElem.mp hpair s t hs (by omega) hlt_st
          exact (lt_irrefl _) (lt_trans hlt hx1)
      · rcases Nat.eq_or_lt_of_le hts with rfl | hlt_ts
        · exact (lt_irrefl _) hx2
        · have hlt := List.pairwise_iff_getElem.mp hpair (t + 1) s ht hs hlt_ts
          exact (lt_irrefl _) (lt_trans hx2 hlt)
    have hx1_not : x₁ ∉ idxs :=
      hnot_mem x₁ (Fin.lt_def.mpr (by dsimp [x₁]; omega)) (Fin.lt_def.mpr (by dsimp [x₁]; omega))
    have hx2_not : x₂ ∉ idxs :=
      hnot_mem x₂ (Fin.lt_def.mpr (by dsimp [x₂]; omega)) (Fin.lt_def.mpr (by dsimp [x₂]; omega))
    have hcz1 : (c₀ x₁).val = 0 := by
      by_contra hne
      apply hx1_not
      exact List.mem_filter.mpr ⟨List.mem_finRange x₁, by simpa using hne⟩
    have hcz2 : (c₀ x₂).val = 0 := by
      by_contra hne
      apply hx2_not
      exact List.mem_filter.mpr ⟨List.mem_finRange x₂, by simpa using hne⟩
    have hd := (isSPackingColoring_pathGraph_iff.mp hc₀) x₁ x₂
      (Fin.lt_def.mpr (by dsimp [x₁, x₂]; omega)) (Fin.ext (by rw [hcz1, hcz2]))
    rw [hcz1, h0] at hd
    dsimp only [x₁, x₂] at hd
    omega
  intro p q hpq hq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have h1 : p ≤ p + d := by omega
    have h2 : p + d < idxs.length := by omega
    have ihd := ih h1 h2
    have hst := hstep (p + d) (by omega)
    have hle_pq : (idxs[p]'(by omega)).val ≤ (idxs[p + d]'h2).val := by
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · simp [← heq]
      · exact le_of_lt (List.pairwise_iff_getElem.mp hpair p (p + d) (by omega) h2 hlt)
    have heq_idx : (idxs[p + (d + 1)]'hq).val = (idxs[p + d + 1]'(by omega)).val := by
      simp [Nat.add_assoc]
    rw [heq_idx]
    omega

/-- For `1 ≤ n` and `S ∈ InS1`, there exists an optimal $S$-packing coloring of `pathGraph n`
assigning color `0` (`1` in 1-based indexing) to every vertex `i` with `i.val % 2 = 0`. -/
theorem lem_path1_i {n : ℕ} (hn : 1 ≤ n) {S : PackingSequence} (hS : InS1 S) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (c : Fin n → Fin k),
      (k : ℕ∞) = (pathGraph n).spackingChromaticNumber S ∧
      (pathGraph n).IsSPackingColoring S c ∧
      ∀ i : Fin n, i.val % 2 = 0 → c i = ⟨0, hk⟩ := by
  rw [inS1_iff] at hS
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle_n : (pathGraph n).spackingChromaticNumber S ≤ n :=
    (pathGraph n).spackingChromaticNumber_le_card S |>.trans (by simp)
  have hne_top : (pathGraph n).spackingChromaticNumber S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle_n
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h1_le : (1 : ℕ∞) ≤ (k : ℕ∞) := by
    rw [hk_eq]
    exact (pathGraph n).one_le_spackingChromaticNumber S
  have hk : 1 ≤ k := by exact_mod_cast h1_le
  have hcol : (pathGraph n).IsSPackingColorable S k :=
    spackingChromaticNumber_le_iff.mp (by rw [← hk_eq])
  obtain ⟨c₀, hc₀⟩ := isSPackingColorable_iff.mp hcol
  let idxs := (List.finRange n).filter (fun i ↦ (c₀ i).val ≠ 0)
  have hlen : n / 2 ≤ idxs.length :=
    length_le_filter_ne_zero_of_isSPackingColoring hS hc₀
  have hpair : idxs.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter (fun i ↦ (c₀ i).val ≠ 0)
  have hgap := gap_le_two_of_filter_ne_zero hS hc₀
  let c : Fin n → Fin k := fun i ↦
    if i.val % 2 = 0 then ⟨0, hk⟩
    else if h : i.val / 2 < idxs.length then c₀ idxs[i.val / 2]
    else ⟨0, hk⟩
  refine ⟨k, hk, c, hk_eq, ?_, fun i hi ↦ ?_⟩
  · rw [isSPackingColoring_pathGraph_iff]
    intro u v huv heq
    have hlt : u.val < v.val := huv
    have hcz : ∀ x : Fin n, (hx : x.val % 2 ≠ 0) →
        c x = c₀ (idxs[x.val / 2]'(by have := x.isLt; omega)) ∧ (c x).val ≠ 0 := by
      intro x hx
      have hx_lt : x.val / 2 < idxs.length := by
        have := x.isLt
        omega
      have hc_eq : c x = c₀ idxs[x.val / 2] := by
        dsimp only [c]
        split_ifs
        · exact absurd ‹_› hx
        · rfl
      have hmem : idxs[x.val / 2] ∈ idxs := List.getElem_mem hx_lt
      have hne0 : (c₀ idxs[x.val / 2]).val ≠ 0 := by
        simpa [idxs] using (List.mem_filter.mp hmem).2
      exact ⟨hc_eq, by rw [hc_eq]; exact hne0⟩
    by_cases hu_even : u.val % 2 = 0
    · have hcu : c u = ⟨0, hk⟩ := by simp [c, hu_even]
      have hv_even : v.val % 2 = 0 := by
        by_contra hv_odd
        have hnz := (hcz v hv_odd).2
        rw [← heq, hcu] at hnz
        exact hnz rfl
      have hsub : 2 ≤ v.val - u.val := by omega
      rw [hcu]
      dsimp only
      rw [hS]
      omega
    · have hcv_nz : (c v).val ≠ 0 := by
        rw [← heq]
        exact (hcz u hu_even).2
      have hv_odd : v.val % 2 ≠ 0 := by
        intro hv_even
        have hcv : c v = ⟨0, hk⟩ := by simp [c, hv_even]
        rw [hcv] at hcv_nz
        exact hcv_nz rfl
      have hcu_eq := (hcz u hu_even).1
      have hcv_eq := (hcz v hv_odd).1
      have hu_lt_len : u.val / 2 < idxs.length := by
        have := u.isLt
        omega
      have hv_lt_len : v.val / 2 < idxs.length := by
        have := v.isLt
        omega
      have hpq : u.val / 2 < v.val / 2 := by omega
      have hidxs_lt : idxs[u.val / 2] < idxs[v.val / 2] :=
        List.pairwise_iff_getElem.mp hpair (u.val / 2) (v.val / 2) hu_lt_len hv_lt_len hpq
      have hc0_eq : c₀ idxs[u.val / 2] = c₀ idxs[v.val / 2] := by
        rw [← hcu_eq, ← hcv_eq, heq]
      have hd0 := (isSPackingColoring_pathGraph_iff.mp hc₀) _ _ hidxs_lt hc0_eq
      have hgap_uv := hgap (u.val / 2) (v.val / 2) (le_of_lt hpq) hv_lt_len
      rw [hcu_eq]
      dsimp only [idxs] at hd0 ⊢
      omega
  · simp [c, hi]

private def interleaveZero {m p k : ℕ} (hmp : m / 2 ≤ p) (c' : Fin p → Fin k) (i : Fin m) :
    Fin (k + 1) :=
  if h : i.val % 2 = 0 then 0
  else (c' ⟨i.val / 2, lt_of_lt_of_le (by have := i.isLt; omega) hmp⟩).succ

private theorem interleaveZero_eq_cases {m p k : ℕ} (hmp : m / 2 ≤ p) (c' : Fin p → Fin k)
    {u v : Fin m} (heq : interleaveZero hmp c' u = interleaveZero hmp c' v) :
    (u.val % 2 = 0 ∧ v.val % 2 = 0 ∧ interleaveZero hmp c' u = 0) ∨
      ∃ (hu : u.val % 2 ≠ 0) (hv : v.val % 2 ≠ 0),
        let pu : Fin p := ⟨u.val / 2, lt_of_lt_of_le (by have := u.isLt; omega) hmp⟩
        let pv : Fin p := ⟨v.val / 2, lt_of_lt_of_le (by have := v.isLt; omega) hmp⟩
        c' pu = c' pv ∧ interleaveZero hmp c' u = (c' pu).succ := by
  dsimp only [interleaveZero] at heq ⊢
  split_ifs at heq with hu hv hv
  · exact Or.inl ⟨hu, hv, by simp [hu]⟩
  · exact absurd heq (Fin.succ_ne_zero _).symm
  · exact absurd heq (Fin.succ_ne_zero _)
  · exact Or.inr ⟨hu, hv, Fin.succ_inj.mp heq, by simp [hu]⟩

private theorem interleaveZero_succ_bound {S S' : PackingSequence}
    (hSS' : ∀ i : ℕ, S' i = S (i + 1) / 2) {p k d' d : ℕ} (c' : Fin p → Fin k)
    {a : Fin p} (hd' : S' (c' a).val < d') (h2d : 2 * d' ≤ d) :
    S (c' a).succ.val < d := by
  have hss := hSS' (c' a).val
  rw [Fin.val_succ]
  omega

/-- Path halving identity (`\label{eq:path-half}`): for `2 ≤ n`, `S ∈ InS1`, and
`∀ i, S' i = S (i + 1) / 2`,
`(pathGraph n).spackingChromaticNumber S = (pathGraph (n / 2)).spackingChromaticNumber S' + 1`. -/
theorem lem_path1_ii {n : ℕ} (hn : 2 ≤ n) {S S' : PackingSequence} (hS : InS1 S)
    (hSS' : ∀ i : ℕ, S' i = S (i + 1) / 2) :
    (pathGraph n).spackingChromaticNumber S =
      (pathGraph (n / 2)).spackingChromaticNumber S' + 1 := by
  have hS0 : S 0 = 1 := (inS1_iff S).mp hS
  refine le_antisymm ?_ ?_
  · have hn2 : 1 ≤ n / 2 := by omega
    have : Nonempty (Fin (n / 2)) := ⟨⟨0, hn2⟩⟩
    have hle_n2 : (pathGraph (n / 2)).spackingChromaticNumber S' ≤ (n / 2 : ℕ) :=
      (pathGraph (n / 2)).spackingChromaticNumber_le_card S' |>.trans (by simp)
    have hne_top : (pathGraph (n / 2)).spackingChromaticNumber S' ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (n / 2)) hle_n2
    obtain ⟨k', hk'_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
    obtain ⟨c', hc'⟩ :=
      isSPackingColorable_iff.mp (spackingChromaticNumber_le_iff.mp (by rw [← hk'_eq]))
    have hc : (pathGraph n).IsSPackingColoring S (interleaveZero (le_refl (n / 2)) c') := by
      refine isSPackingColoring_pathGraph_iff.mpr fun u v huv heq ↦ ?_
      have hlt : u.val < v.val := huv
      rcases interleaveZero_eq_cases (le_refl (n / 2)) c' heq with
        ⟨hu0, hv0, hcu0⟩ | ⟨hu0, hv0, hc'_eq, hcu⟩
      · rw [hcu0, Fin.val_zero, hS0]
        omega
      · rw [hcu]
        exact interleaveZero_succ_bound hSS' c'
          ((isSPackingColoring_pathGraph_iff.mp hc') _ _
            (Fin.lt_def.mpr (by dsimp only; omega)) hc'_eq)
          (by dsimp only; omega)
    have hle : (pathGraph n).spackingChromaticNumber S ≤ (k' + 1 : ℕ) :=
      spackingChromaticNumber_le_of_isSPackingColorable (isSPackingColorable_iff.mpr ⟨_, hc⟩)
    simpa [← hk'_eq] using hle
  · obtain ⟨k, hk, c, hk_eq, hc, hceven⟩ := lem_path1_i (by omega : 1 ≤ n) hS
    have hk2 : 2 ≤ k := by
      by_contra! hk_lt
      have hk1 : k = 1 := by omega
      have hc0 : c ⟨0, by omega⟩ = ⟨0, hk⟩ := hceven ⟨0, by omega⟩ rfl
      have hc1 : c ⟨1, by omega⟩ = ⟨0, hk⟩ := by
        apply Fin.ext
        have := (c ⟨1, by omega⟩).isLt
        dsimp only
        omega
      have hlt01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ :=
        Fin.lt_def.mpr Nat.zero_lt_one
      have hd := (isSPackingColoring_pathGraph_iff.mp hc) ⟨0, by omega⟩ ⟨1, by omega⟩
        hlt01 (by rw [hc0, hc1])
      rw [hc0] at hd
      dsimp only at hd
      rw [hS0] at hd
      omega
    have hodd_nz : ∀ j : Fin (n / 2), 1 ≤ (c ⟨2 * j.val + 1, by have := j.isLt; omega⟩).val := by
      intro j
      have hj := j.isLt
      have h0j := hceven ⟨2 * j.val, by omega⟩ (by dsimp only; omega)
      by_contra! hlt1
      have h1j : c ⟨2 * j.val + 1, by omega⟩ = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
      have hd := (isSPackingColoring_pathGraph_iff.mp hc)
        ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (by rw [h0j, h1j])
      rw [h0j] at hd
      dsimp only at hd
      rw [hS0] at hd
      omega
    let c' : Fin (n / 2) → Fin (k - 1) := fun j ↦
      ⟨(c ⟨2 * j.val + 1, by have := j.isLt; omega⟩).val - 1, by
        have hj := j.isLt
        have hlt := (c ⟨2 * j.val + 1, by omega⟩).isLt
        have hpos := hodd_nz j
        omega⟩
    have hc' : (pathGraph (n / 2)).IsSPackingColoring S' c' := by
      rw [isSPackingColoring_pathGraph_iff]
      intro a b hab heq
      have hlt : a.val < b.val := hab
      have ha := a.isLt
      have hb := b.isLt
      have hc_eq : c ⟨2 * a.val + 1, by omega⟩ = c ⟨2 * b.val + 1, by omega⟩ := by
        apply Fin.ext
        have hval := Fin.mk.inj heq
        have ha1 := hodd_nz a
        have hb1 := hodd_nz b
        omega
      have hd := (isSPackingColoring_pathGraph_iff.mp hc)
        ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val + 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)) hc_eq
      have ha1 := hodd_nz a
      have hc_val : (c ⟨2 * a.val + 1, by omega⟩).val = (c' a).val + 1 := by
        dsimp only [c']
        omega
      dsimp only at hd
      rw [hc_val] at hd
      rw [hSS']
      omega
    have hle' : (pathGraph (n / 2)).spackingChromaticNumber S' ≤ ((k - 1 : ℕ) : ℕ∞) :=
      spackingChromaticNumber_le_of_isSPackingColorable (isSPackingColorable_iff.mpr ⟨c', hc'⟩)
    calc (pathGraph (n / 2)).spackingChromaticNumber S' + 1
        ≤ ((k - 1 : ℕ) : ℕ∞) + 1 := add_le_add hle' le_rfl
      _ = (k : ℕ∞) := by
        norm_cast
        omega
      _ = (pathGraph n).spackingChromaticNumber S := hk_eq

/-- Path halving identity instantiated on `halveSeq S h2`. -/
theorem lem_path1_ii_halveSeq {n : ℕ} (hn : 2 ≤ n) {S : PackingSequence} (hS : InS1 S)
    (h2 : 2 ≤ S 1) :
    (pathGraph n).spackingChromaticNumber S =
      (pathGraph (n / 2)).spackingChromaticNumber (halveSeq S h2) + 1 :=
  lem_path1_ii hn hS (fun i ↦ halveSeq_apply S h2 i)

/-- Appending a single vertex to an even-order path does not increase its $S$-packing chromatic
number when `S ∈ InS1`. -/
theorem lem_path2_i {n : ℕ} (hn : 1 ≤ n) (heven : Even n) {S : PackingSequence} (hS : InS1 S) :
    (pathGraph (n + 1)).spackingChromaticNumber S = (pathGraph n).spackingChromaticNumber S := by
  refine le_antisymm ?_ (spackingChromaticNumber_pathGraph_le_of_le (Nat.le_succ n) S)
  obtain ⟨k, hk, c, hk_eq, hc, hceven⟩ := lem_path1_i hn hS
  have hS0 : S 0 = 1 := (inS1_iff S).mp hS
  have hn2 : 2 ≤ n := by
    obtain ⟨m, rfl⟩ := heven
    omega
  have hlast_nz : c ⟨n - 1, by omega⟩ ≠ ⟨0, hk⟩ := by
    intro h0_last
    have hprev := hceven ⟨n - 2, by omega⟩ (by
      dsimp only
      obtain ⟨m, rfl⟩ := heven
      omega)
    have hd := (isSPackingColoring_pathGraph_iff.mp hc)
      ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)) (by rw [hprev, h0_last])
    rw [hprev] at hd
    dsimp only at hd
    rw [hS0] at hd
    omega
  let c' : Fin (n + 1) → Fin k := fun i ↦
    if h : i.val < n then c ⟨i.val, h⟩ else ⟨0, hk⟩
  have hc' : (pathGraph (n + 1)).IsSPackingColoring S c' := by
    rw [isSPackingColoring_pathGraph_iff]
    intro u v huv heq
    have hlt : u.val < v.val := huv
    have hv := v.isLt
    have hu_lt : u.val < n := by omega
    have hcu' : c' u = c ⟨u.val, hu_lt⟩ := by
      dsimp only [c']
      split_ifs
      rfl
    by_cases hv_lt : v.val < n
    · have hcv' : c' v = c ⟨v.val, hv_lt⟩ := by
        dsimp only [c']
        split_ifs
        rfl
      rw [hcu', hcv'] at heq
      rw [hcu']
      exact (isSPackingColoring_pathGraph_iff.mp hc) ⟨u.val, hu_lt⟩ ⟨v.val, hv_lt⟩
        (Fin.lt_def.mpr hlt) heq
    · have hcv' : c' v = ⟨0, hk⟩ := by
        dsimp only [c']
        split_ifs
        rfl
      rw [hcu', hcv'] at heq
      have hvn : v.val = n := by omega
      have hu_ne : u.val ≠ n - 1 := by
        intro hun
        apply hlast_nz
        convert heq using 2
        exact Fin.ext hun.symm
      have hsub : 2 ≤ v.val - u.val := by omega
      rw [hcu', heq]
      dsimp only
      rw [hS0]
      omega
  calc (pathGraph (n + 1)).spackingChromaticNumber S ≤ (k : ℕ∞) :=
        spackingChromaticNumber_le_of_isSPackingColorable (isSPackingColorable_iff.mpr ⟨c', hc'⟩)
    _ = (pathGraph n).spackingChromaticNumber S := hk_eq

/-- Rounding entries of `S ∈ InS1` at indices `1 ≤ i` up to the odd ceiling threshold
`oddCeilThreshold (S i)` preserves the $S$-packing chromatic number of `pathGraph n`. -/
theorem lem_path2_ii {n : ℕ} (hn : 1 ≤ n) {S S' : PackingSequence} (hS : InS1 S) (hS' : InS1 S')
    (hrel : ∀ i : ℕ, 1 ≤ i → S' i = oddCeilThreshold (S i) ∨ S' i = S i) :
    (pathGraph n).spackingChromaticNumber S' = (pathGraph n).spackingChromaticNumber S := by
  have hS0 : S 0 = 1 := (inS1_iff S).mp hS
  have hS'0 : S' 0 = 1 := (inS1_iff S').mp hS'
  have hle_seq : ∀ i : ℕ, S i ≤ S' i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hS0, hS'0]
    · rcases hrel i hi with heq | heq
      · rw [heq]
        exact le_oddCeilThreshold (S i)
      · rw [heq]
  refine le_antisymm ?_ (obs_basic (pathGraph n) hle_seq)
  obtain ⟨k, hk, c, hk_eq, hc, hceven⟩ := lem_path1_i hn hS
  have hc' : (pathGraph n).IsSPackingColoring S' c := by
    rw [isSPackingColoring_pathGraph_iff]
    intro u v huv heq
    have hd := (isSPackingColoring_pathGraph_iff.mp hc) u v huv heq
    by_cases hcz : (c u).val = 0
    · rw [hcz, hS0] at hd
      rw [hcz, hS'0]
      exact hd
    · have hu_odd : u.val % 2 = 1 := by
        by_contra hu_ne
        have hu_even : u.val % 2 = 0 := by omega
        have hcu := hceven u hu_even
        exact hcz (congrArg Fin.val hcu)
      have hv_odd : v.val % 2 = 1 := by
        by_contra hv_ne
        have hv_even : v.val % 2 = 0 := by omega
        have hcv := hceven v hv_even
        rw [heq, hcv] at hcz
        exact hcz rfl
      have hdiff_even : (v.val - u.val) % 2 = 0 := by omega
      rcases hrel (c u).val (by omega) with h_odd | h_eq
      · rw [h_odd, oddCeilThreshold_eq_ite]
        split_ifs <;> omega
      · rw [h_eq]
        exact hd
  calc (pathGraph n).spackingChromaticNumber S' ≤ (k : ℕ∞) :=
        spackingChromaticNumber_le_of_isSPackingColorable (isSPackingColorable_iff.mpr ⟨c, hc'⟩)
    _ = (pathGraph n).spackingChromaticNumber S := hk_eq

end PathLemmas

/-! ### 3. Cycle Halving Bound and Criticality Preservation -/

section CycleLemmas

/-- Even-cycle halving upper bound: for `3 ≤ n`, `S ∈ InS1`, and `∀ i, S' i = S (i + 1) / 2`,
`(cycleGraph (2 * n)).spackingChromaticNumber S ≤
  (cycleGraph n).spackingChromaticNumber S' + 1`. -/
theorem lem_cycle_i {n : ℕ} (hn : 3 ≤ n) {S S' : PackingSequence} (hS : InS1 S)
    (hSS' : ∀ i : ℕ, S' i = S (i + 1) / 2) :
    (cycleGraph (2 * n)).spackingChromaticNumber S ≤
      (cycleGraph n).spackingChromaticNumber S' + 1 := by
  have hS0 : S 0 = 1 := (inS1_iff S).mp hS
  have hne_top : (cycleGraph n).spackingChromaticNumber S' ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n)
      (((cycleGraph n).spackingChromaticNumber_le_card S').trans (by simp))
  obtain ⟨k', hk'_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  obtain ⟨c', hc'⟩ :=
    isSPackingColorable_iff.mp (spackingChromaticNumber_le_iff.mp (by rw [← hk'_eq]))
  have hc : (cycleGraph (2 * n)).IsSPackingColoring S
      (interleaveZero (by omega : (2 * n) / 2 ≤ n) c') := by
    refine isSPackingColoring_cycleGraph_lt_iff.mpr fun u v huv heq ↦ ?_
    have hu : u.val < 2 * n := u.isLt
    have hv : v.val < 2 * n := v.isLt
    have hlt : u.val < v.val := huv
    rcases interleaveZero_eq_cases (by omega : (2 * n) / 2 ≤ n) c' heq with
      ⟨hu0, hv0, hcu0⟩ | ⟨hu0, hv0, hc'_eq, hcu⟩
    · rw [hcu0, Fin.val_zero, hS0]
      omega
    · rw [hcu]
      exact interleaveZero_succ_bound hSS' c'
        ((isSPackingColoring_cycleGraph_lt_iff.mp hc') _ _
          (Fin.lt_def.mpr (by dsimp only; omega)) hc'_eq)
        (by dsimp only; omega)
  have hle : (cycleGraph (2 * n)).spackingChromaticNumber S ≤ (k' + 1 : ℕ) :=
    spackingChromaticNumber_le_of_isSPackingColorable (isSPackingColorable_iff.mpr ⟨_, hc⟩)
  simpa [← hk'_eq] using hle

/-- Preservation of $\chi_S$-criticality under cycle halving: for `3 ≤ n`, `S ∈ InS1`, and
`∀ i, S' i = S (i + 1) / 2`, if `cycleGraph (2 * n)` is $\chi_S$-critical, then `cycleGraph n`
is $\chi_{S'}$-critical. -/
theorem lem_cycle_ii {n : ℕ} (hn : 3 ≤ n) {S S' : PackingSequence} (hS : InS1 S)
    (hSS' : ∀ i : ℕ, S' i = S (i + 1) / 2) :
    (cycleGraph (2 * n)).IsSPackingCritical S → (cycleGraph n).IsSPackingCritical S' := by
  rw [isSPackingCritical_cycleGraph_iff (by omega : 3 ≤ 2 * n) S,
    isSPackingCritical_cycleGraph_iff hn S']
  intro hcrit
  have hpath : (pathGraph (2 * n)).spackingChromaticNumber S =
      (pathGraph n).spackingChromaticNumber S' + 1 := by
    have h := lem_path1_ii (by omega : 2 ≤ 2 * n) hS hSS'
    rwa [show 2 * n / 2 = n by omega] at h
  have hcyc := lem_cycle_i hn hS hSS'
  have hlt : (pathGraph n).spackingChromaticNumber S' + 1 <
      (cycleGraph n).spackingChromaticNumber S' + 1 :=
    lt_of_lt_of_le (hpath ▸ hcrit) hcyc
  exact (WithTop.add_lt_add_iff_right (ENat.natCast_ne_top 1)).mp hlt

end CycleLemmas

end Papers.arxiv_2604_02267
