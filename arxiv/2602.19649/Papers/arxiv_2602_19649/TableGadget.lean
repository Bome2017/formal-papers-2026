module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19649.LowerBoundGadgets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Gadgets: Disjoint-Alphabet Repetition and the Two-Dimensional Table Gadget

This module constructs the combinatorial building blocks for Section 4.2 (`\label{sec:lb-two}`,
`main.tex:1387-1565`) of Bathie, Huber, Lagarde, and Zemmari (`arXiv:2602.19649`):

- `repWord`, `length_repWord`, `wordHammingDist_repWord`, `lz77Complexity_repWord`, `encodeProd`,
  `encodeProd_injective`: disjoint-alphabet $r$-fold concatenation and finite-alphabet encoding.
- `TSym`, `tCore`, `tCell`, `tHead`, `tHeadEdited`, `tGrid`, `tWord`, `tEdited`: the 2D table
  construction $u_\ell = a^m b a^m \# \cdot \prod_{i, j} a^i b a^j \#_{i, j}$ and single-edit
  variant $u'_\ell = a^m c a^m \# \cdot \prod_{i, j} a^i b a^j \#_{i, j}$ (`main.tex:1395-1465`),
  together with exact non-overlapping LZ77 complexity formulas `lz77Complexity_tWord` and
  `lz77Complexity_tEdited`.
-/

public section

namespace Papers.arxiv_2602_19649

/-! ## General disjoint-alphabet repetition and finite-alphabet product encoding -/

section DisjointRepetition

/-- `r`-fold concatenation of `u` over pairwise disjoint tagged alphabets `Fin r × β`. -/
@[expose] def repWord {β : Type*} (r : ℕ) (u : List β) : List (Fin r × β) :=
  ((List.finRange r).map fun l ↦ u.map (l, ·)).flatten

theorem length_repWord {β : Type*} (r : ℕ) (u : List β) :
    (repWord r u).length = r * u.length := by
  suffices ∀ (ls : List (Fin r)),
      ((ls.map fun l ↦ u.map (l, ·)).flatten).length = ls.length * u.length by
    simpa [repWord] using this (List.finRange r)
  intro ls
  induction ls with
  | nil => simp
  | cons l rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map, ih,
      List.length_cons]
    ring

theorem wordHammingDist_repWord {β : Type*} [DecidableEq β] (r : ℕ) {u u' : List β}
    (hlen : u'.length = u.length) :
    wordHammingDist (repWord r u) (repWord r u') = r * wordHammingDist u u' := by
  suffices ∀ (ls : List (Fin r)),
      wordHammingDist ((ls.map fun l ↦ u.map (l, ·)).flatten)
        ((ls.map fun l ↦ u'.map (l, ·)).flatten) = ls.length * wordHammingDist u u' ∧
      ((ls.map fun l ↦ u'.map (l, ·)).flatten).length =
        ((ls.map fun l ↦ u.map (l, ·)).flatten).length by
    simpa [repWord] using (this (List.finRange r)).1
  intro ls
  induction ls with
  | nil => simp
  | cons l rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons]
    have hinj : Function.Injective (fun x : β ↦ (l, x)) := fun _ _ h ↦ (Prod.mk.inj h).2
    refine ⟨?_, by simp [hlen, ih.2]⟩
    rw [wordHammingDist_append (by simp [hlen]) ih.2, wordHammingDist_map_of_injective hinj, ih.1]
    ring

theorem lz77Complexity_repWord {β : Type*} [DecidableEq β] (r : ℕ) {u : List β}
    (hfresh : ∃ u_init sym, u = u_init ++ [sym] ∧ sym ∉ u_init) :
    lz77Complexity (repWord r u) = r * lz77Complexity u := by
  obtain ⟨u_init, sym, hu_eq, hsym_not⟩ := hfresh
  suffices ∀ (ls : List (Fin r)), ls.Nodup →
      lz77Complexity ((ls.map fun l ↦ u.map (l, ·)).flatten) = ls.length * lz77Complexity u by
    simpa [repWord] using this (List.finRange r) (List.nodup_finRange r)
  intro ls hnd
  induction ls with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.length_nil, zero_mul]
    exact Nat.eq_zero_of_not_pos fun hp ↦ (lz77Complexity_pos_iff.mp hp) rfl
  | cons l rest ih =>
    rw [List.nodup_cons] at hnd
    have hinj : Function.Injective (fun x : β ↦ (l, x)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rcases rest with _ | ⟨l₂, rest'⟩
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.length_singleton, one_mul]
      exact lz77Complexity_map_of_injective hinj u
    · rw [List.map_cons, List.flatten_cons, lz77Complexity_append_of_disjoint,
        lz77Complexity_map_of_injective hinj, ih hnd.2]
      · simp only [List.length_cons]
        ring
      · intro x_init d hx_eq
        have hmap_end : u.map (l, ·) = u_init.map (l, ·) ++ [(l, sym)] := by
          simp [hu_eq]
        rw [hmap_end] at hx_eq
        obtain ⟨hx_pre, hd_eq⟩ := append_singleton_inj hx_eq.symm
        rw [hx_pre, hd_eq]
        intro hmem
        obtain ⟨y, hy, heq_y⟩ := List.mem_map.mp hmem
        exact hsym_not ((Prod.mk.inj heq_y).2 ▸ hy)
      · intro p hp hmem_l
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem_l
        rw [List.map_cons, List.flatten_cons] at hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨_, _, hp_eq⟩ := List.mem_map.mp hp1
          have hl_eq : l₂ = l := (Prod.mk.inj hp_eq).1
          exact hnd.1 (hl_eq ▸ List.mem_cons_self)
        · obtain ⟨w', hw'_mem, hp_w'⟩ := List.mem_flatten.mp hp2
          obtain ⟨l', hl'_mem, rfl⟩ := List.mem_map.mp hw'_mem
          obtain ⟨_, _, hp_eq⟩ := List.mem_map.mp hp_w'
          have hl'_eq : l' = l := (Prod.mk.inj hp_eq).1
          exact hnd.1 (hl'_eq ▸ List.mem_cons_of_mem l₂ hl'_mem)

/-- Injective encoding of `Fin r × β` into `Fin (r * K)` given `enc : β → Fin K`. -/
def encodeProd {β : Type*} (r K : ℕ) (enc : β → Fin K) (p : Fin r × β) : Fin (r * K) :=
  ⟨p.1.1 * K + (enc p.2).1, by
    have h1 : p.1.1 + 1 ≤ r := p.1.2
    have h2 : (enc p.2).1 < K := (enc p.2).2
    nlinarith⟩

theorem encodeProd_injective {β : Type*} {r K : ℕ} {enc : β → Fin K}
    (hf : Function.Injective enc) :
    Function.Injective (encodeProd r K enc) := by
  rintro ⟨l₁, x₁⟩ ⟨l₂, x₂⟩ h
  have hnat : l₁.1 * K + (enc x₁).1 = l₂.1 * K + (enc x₂).1 := Fin.mk.inj h
  have hx1 : (enc x₁).1 < K := (enc x₁).2
  have hx2 : (enc x₂).1 < K := (enc x₂).2
  have hl_eq : l₁.1 = l₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : l₁.1 + 1 ≤ l₂.1 := hlt
      nlinarith
    · have : l₂.1 + 1 ≤ l₁.1 := hgt
      nlinarith
  have hl_fin : l₁ = l₂ := Fin.ext hl_eq
  subst hl_fin
  have hx_eq : enc x₁ = enc x₂ := Fin.ext (by omega)
  exact Prod.ext rfl (hf hx_eq)

end DisjointRepetition

/-! ## Section 4.2 Two-Dimensional Table Gadget (`main.tex:1387-1488`) -/

/-- Alphabet $\{a, b, c, \#\} \cup \{\#_{i, j} : 0 \le i, j \le m\}$ for a single block of the
Section 4.2 Part 1 construction (`main.tex:1395-1405`). -/
inductive TSym (m : ℕ) : Type
  | a : TSym m
  | b : TSym m
  | c : TSym m
  | sharpHead : TSym m
  | sharpCell : Fin (m + 1) → Fin (m + 1) → TSym m
  deriving DecidableEq

/-- Delimiter-free cell core $a^i b a^j$ (`main.tex:1401`). -/
@[expose] def tCore (m i j : ℕ) : List (TSym m) :=
  List.replicate i TSym.a ++ [TSym.b] ++ List.replicate j TSym.a

/-- Table cell $u_{i, j} = a^i b a^j \#_{i, j}$ (`main.tex:1401`). -/
@[expose] def tCell (m : ℕ) (i j : Fin (m + 1)) : List (TSym m) :=
  tCore m i.1 j.1 ++ [TSym.sharpCell i j]

/-- Unedited header $a^m b a^m \#$ (`main.tex:1403`). -/
@[expose] def tHead (m : ℕ) : List (TSym m) :=
  tCore m m m ++ [TSym.sharpHead]

/-- Edited header $a^m c a^m \#$ (`main.tex:1404`). -/
@[expose] def tHeadEdited (m : ℕ) : List (TSym m) :=
  List.replicate m TSym.a ++ [TSym.c] ++ List.replicate m TSym.a ++ [TSym.sharpHead]

/-- Flat lexicographic table $\prod_{i=0}^m \prod_{j=0}^m u_{i, j}$ indexed by
`idx ∈ [0, (m + 1)^2)` via `i = idx / (m + 1)` and `j = idx % (m + 1)` (`main.tex:1403`). -/
@[expose] def tGrid (m : ℕ) : List (TSym m) :=
  ((List.range ((m + 1) * (m + 1))).attach.map fun ⟨idx, hidx⟩ ↦
    tCell m
      ⟨idx / (m + 1),
        Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using List.mem_range.mp hidx)⟩
      ⟨idx % (m + 1), Nat.mod_lt _ (by omega)⟩).flatten

/-- Single-block unedited word $u_\ell = a^m b a^m \# \cdot \prod_{i, j} u_{i, j}$
(`main.tex:1403`). -/
@[expose] def tWord (m : ℕ) : List (TSym m) :=
  tHead m ++ tGrid m

/-- Single-block edited word $u'_\ell = a^m c a^m \# \cdot \prod_{i, j} u_{i, j}$
(`main.tex:1404`). -/
@[expose] def tEdited (m : ℕ) : List (TSym m) :=
  tHeadEdited m ++ tGrid m

theorem wordHammingDist_tWord_tEdited (m : ℕ) :
    wordHammingDist (tWord m) (tEdited m) = 1 ∧ (tEdited m).length = (tWord m).length := by
  have hhead_len : (tHeadEdited m).length = (tHead m).length := by
    simp [tHeadEdited, tHead, tCore]
  refine ⟨?_, by simp [tWord, tEdited, hhead_len]⟩
  rw [tWord, tEdited, wordHammingDist_append hhead_len rfl, wordHammingDist_self, Nat.add_zero]
  have hs1 : tHead m = List.replicate m (TSym.a (m := m)) ++
      ([TSym.b] ++ (List.replicate m TSym.a ++ [TSym.sharpHead])) := by
    simp [tHead, tCore, List.append_assoc]
  have hs2 : tHeadEdited m = List.replicate m (TSym.a (m := m)) ++
      ([TSym.c] ++ (List.replicate m TSym.a ++ [TSym.sharpHead])) := by
    simp [tHeadEdited, List.append_assoc]
  have hne_bc : (TSym.b : TSym m) ≠ TSym.c := fun h ↦ nomatch h
  rw [hs1, hs2, wordHammingDist_append rfl (by simp), wordHammingDist_self, Nat.zero_add,
    wordHammingDist_append (by simp) rfl, wordHammingDist_self, Nat.add_zero,
    wordHammingDist_singleton_of_ne hne_bc]

private def swapBC (m : ℕ) : TSym m → TSym m
  | .a => .a
  | .b => .c
  | .c => .b
  | .sharpHead => .sharpHead
  | .sharpCell i j => .sharpCell i j

private theorem swapBC_injective (m : ℕ) : Function.Injective (swapBC m) := by
  intro x y h
  rcases x with _ | _ | _ | _ | ⟨i₁, j₁⟩ <;>
    rcases y with _ | _ | _ | _ | ⟨i₂, j₂⟩ <;>
    simp only [swapBC, reduceCtorEq, TSym.sharpCell.injEq] at h ⊢
  exact h

theorem lz77Complexity_tHeadEdited_eq (m : ℕ) :
    lz77Complexity (tHeadEdited m) = lz77Complexity (tHead m) := by
  have hmap : (tHead m).map (swapBC m) = tHeadEdited m := by
    simp [tHead, tCore, tHeadEdited, swapBC, List.append_assoc]
  rw [← hmap, lz77Complexity_map_of_injective (swapBC_injective m)]

theorem lz77Complexity_tHead_triNum_le (q : ℕ) :
    lz77Complexity (tHead (triNum q)) ≤ 2 * q + 2 := by
  set m := triNum q
  have h1 : lz77Complexity (List.replicate m (TSym.a (m := m))) ≤ q :=
    lz77Complexity_replicate_triNum_le TSym.a q
  have h1b : lz77Complexity ([TSym.b] : List (TSym m)) = 1 :=
    lz77Complexity_nodup_eq_length (List.nodup_singleton _)
  have h1s : lz77Complexity ([TSym.sharpHead] : List (TSym m)) = 1 :=
    lz77Complexity_nodup_eq_length (List.nodup_singleton _)
  calc lz77Complexity (tHead m)
      = lz77Complexity (((List.replicate m TSym.a ++ [TSym.b]) ++ List.replicate m TSym.a) ++
          [TSym.sharpHead]) := rfl
    _ ≤ lz77Complexity ((List.replicate m TSym.a ++ [TSym.b]) ++ List.replicate m TSym.a) +
          lz77Complexity [TSym.sharpHead] := lz77Complexity_append_le _ _
    _ ≤ lz77Complexity (List.replicate m TSym.a ++ [TSym.b]) +
          lz77Complexity (List.replicate m TSym.a) + lz77Complexity [TSym.sharpHead] :=
        Nat.add_le_add_right (lz77Complexity_append_le _ _) _
    _ ≤ (lz77Complexity (List.replicate m TSym.a) + lz77Complexity [TSym.b]) +
          lz77Complexity (List.replicate m TSym.a) + lz77Complexity [TSym.sharpHead] :=
        Nat.add_le_add_right (Nat.add_le_add_right (lz77Complexity_append_le _ _) _) _
    _ ≤ (q + 1) + q + 1 := by omega
    _ = 2 * q + 2 := by omega

private theorem two_mul_sum_map_add (a K : ℕ) :
    2 * ((List.range K).map fun j ↦ a + j).sum = K * (2 * a + K - 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Nat.mul_add, ih]
    rcases K with _ | K
    · simp
    · have h1 : 2 * a + (K + 1) - 1 = 2 * a + K := by omega
      have h2 : 2 * a + (K + 1 + 1) - 1 = 2 * a + K + 1 := by omega
      rw [h1, h2]
      ring

theorem length_tWord_le (m : ℕ) :
    (tWord m).length ≤ (m + 2) ^ 3 ∧ (m + 1) ^ 2 ≤ (tWord m).length := by
  have hgrid_sum : ∀ r,
      2 * (((List.range (r * (m + 1))).map fun idx ↦
          idx / (m + 1) + idx % (m + 1) + 2).sum) =
        r * (m + 1) * (r + m + 3) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hsplit : (r + 1) * (m + 1) = r * (m + 1) + (m + 1) := by ring
      rw [hsplit, List.range_add, List.map_append, List.sum_append, Nat.mul_add, ih]
      have hmap_shift :
          ((List.range (m + 1)).map (fun x ↦ r * (m + 1) + x)).map
            (fun idx ↦ idx / (m + 1) + idx % (m + 1) + 2) =
            (List.range (m + 1)).map fun j ↦ (r + 2) + j := by
        rw [List.map_map]
        refine List.map_congr_left fun j hj ↦ ?_
        have hj_lt : j < m + 1 := List.mem_range.mp hj
        have hdiv : (r * (m + 1) + j) / (m + 1) = r := by
          rw [Nat.mul_comm r (m + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj_lt,
            Nat.add_zero]
        have hmod : (r * (m + 1) + j) % (m + 1) = j := by
          rw [Nat.mul_comm r (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
        dsimp only [Function.comp_apply]
        omega
      rw [hmap_shift, two_mul_sum_map_add (r + 2) (m + 1)]
      have hsub : 2 * (r + 2) + (m + 1) - 1 = 2 * r + m + 4 := by omega
      rw [hsub]
      ring
  have hgrid_len : (tGrid m).length = (m + 1) ^ 2 * (m + 2) := by
    have h1 : (tGrid m).length =
        ((List.range ((m + 1) * (m + 1))).map fun idx ↦
          idx / (m + 1) + idx % (m + 1) + 2).sum := by
      unfold tGrid
      rw [List.length_flatten, List.map_map]
      have hattach : ∀ (l : List ℕ) (f : {x // x ∈ l} → ℕ) (g : ℕ → ℕ),
          (∀ x hx, f ⟨x, hx⟩ = g x) → (l.attach.map f).sum = (l.map g).sum := by
        intro l f g hfg
        have hmap_eq : l.attach.map f = l.map g := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            simp only [List.getElem_map, List.getElem_attach]
            exact hfg _ _
        rw [hmap_eq]
      refine hattach _ _ _ fun idx _ ↦ ?_
      simp [tCell, tCore]
      omega
    have h2 := hgrid_sum (m + 1)
    rw [← h1] at h2
    nlinarith
  have htot : (tWord m).length = (2 * m + 2) + (m + 1) ^ 2 * (m + 2) := by
    rw [tWord, List.length_append, hgrid_len]
    simp [tHead, tCore]
    omega
  rw [htot]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem tCore_isInfix_tCore_iff {m i j i' j' : ℕ} :
    tCore m i j <:+: tCore m i' j' ↔ i ≤ i' ∧ j ≤ j' := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hget := congrArg (fun l ↦ l[s.length + i]?) hst
    have hlhs : (s ++ tCore m i j ++ t)[s.length + i]? = some TSym.b := by
      have hrew : s ++ tCore m i j ++ t =
          (s ++ List.replicate i TSym.a) ++ ([TSym.b] ++ List.replicate j TSym.a ++ t) := by
        simp [tCore, List.append_assoc]
      rw [hrew, List.getElem?_append_right (by simp)]
      have hidx : s.length + i - (s ++ List.replicate i (TSym.a (m := m))).length = 0 := by simp
      rw [hidx]
      rfl
    have hsi_eq : s.length + i = i' := by
      rw [hlhs] at hget
      by_cases hlt : s.length + i < i'
      · exfalso
        have hrhs : (tCore m i' j')[s.length + i]? = some TSym.a := by
          unfold tCore
          rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
          simp [hlt]
        rw [hrhs] at hget
        nomatch hget
      · by_cases hgt : i' + 1 ≤ s.length + i
        · exfalso
          unfold tCore at hget
          rw [List.getElem?_append_right (by simp; omega)] at hget
          have hmem := List.mem_of_getElem? hget.symm
          simp at hmem
        · omega
    have hlen := congrArg List.length hst
    simp only [List.length_append, tCore, List.length_replicate, List.length_singleton] at hlen
    omega
  · rintro ⟨hi, hj⟩
    refine ⟨List.replicate (i' - i) TSym.a, List.replicate (j' - j) TSym.a, ?_⟩
    unfold tCore
    have h1 : List.replicate (i' - i) (TSym.a (m := m)) ++ List.replicate i TSym.a =
        List.replicate i' TSym.a := by
      rw [← List.replicate_add, Nat.sub_add_cancel hi]
    have h2 : List.replicate j (TSym.a (m := m)) ++ List.replicate (j' - j) TSym.a =
        List.replicate j' TSym.a := by
      rw [← List.replicate_add, Nat.add_sub_of_le hj]
    calc List.replicate (i' - i) TSym.a ++
          (List.replicate i TSym.a ++ [TSym.b] ++ List.replicate j TSym.a) ++
          List.replicate (j' - j) TSym.a
        = (List.replicate (i' - i) TSym.a ++ List.replicate i TSym.a) ++ [TSym.b] ++
            (List.replicate j TSym.a ++ List.replicate (j' - j) TSym.a) := by
          simp only [List.append_assoc]
      _ = List.replicate i' TSym.a ++ [TSym.b] ++ List.replicate j' TSym.a := by rw [h1, h2]

theorem lz77Complexity_tWord (m : ℕ) :
    lz77Complexity (tWord m) = lz77Complexity (tHead m) + (m + 1) ^ 2 := by
  let cellOf : {idx // idx ∈ List.range ((m + 1) * (m + 1))} → List (TSym m) :=
    fun ⟨idx, hidx⟩ ↦
      tCell m
        ⟨idx / (m + 1),
          Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using List.mem_range.mp hidx)⟩
        ⟨idx % (m + 1), Nat.mod_lt _ (by omega)⟩
  let ws₁ := lz77Parse (tHead m)
  let ws₂ := (List.range ((m + 1) * (m + 1))).attach.map cellOf
  have hfl : (ws₁ ++ ws₂).flatten = tWord m := by
    rw [List.flatten_append, flatten_lz77Parse]
    rfl
  have hlen : (ws₁ ++ ws₂).length = lz77Complexity (tHead m) + (m + 1) ^ 2 := by
    simp only [List.length_append, ws₁, ws₂, lz77Complexity_eq_length_lz77Parse, List.length_map,
      List.length_attach, List.length_range]
    ring
  suffices lz77Parse (tWord m) = ws₁ ++ ws₂ by
    rw [lz77Complexity_eq_length_lz77Parse, this, hlen]
  refine lz77Parse_eq_of_isLZ77Exhaustive hfl ?_ ?_
  · rw [isLZ77History_append, flatten_lz77Parse, List.nil_append]
    refine ⟨isLZ77History_lz77Parse (tHead m), ?_⟩
    suffices ∀ (h : List (TSym m)) (is : List {idx // idx ∈ List.range ((m + 1) * (m + 1))}),
        tCore m m m <:+: h → IsLZ77History h (is.map cellOf) from
      this (tHead m) _ ⟨[], [TSym.sharpHead], by simp [tHead]⟩
    intro h is hcore
    induction is generalizing h with
    | nil => simp
    | cons iv rest ih =>
      obtain ⟨idx, hidx⟩ := iv
      simp only [List.map_cons, isLZ77History_cons]
      refine ⟨by simp [cellOf, tCell], ?_, ih _ (hcore.trans ⟨[], _, rfl⟩)⟩
      dsimp only [cellOf, tCell]
      rw [List.dropLast_concat]
      have hi_le : idx / (m + 1) ≤ m := by
        have := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using List.mem_range.mp hidx)
        omega
      have hj_le : idx % (m + 1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
      exact (tCore_isInfix_tCore_iff.mpr ⟨hi_le, hj_le⟩).trans hcore
  · refine isLZ77Exhaustive_of_append [] ws₁ ws₂ (isLZ77Exhaustive_lz77Parse (tHead m))
      (fun _ p_pre p_last heq ↦ ?_) ?_
    · simpa using last_phrase_not_isInfix_of_fresh_last (ws := ws₁)
        (w_init := tCore m m m) (c := TSym.sharpHead) (flatten_lz77Parse (tHead m))
        (by simp [tCore]) (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) heq
    · rw [flatten_lz77Parse, List.nil_append]
      let sharpOf : {idx // idx ∈ List.range ((m + 1) * (m + 1))} → TSym m :=
        fun ⟨idx, hidx⟩ ↦ TSym.sharpCell
          ⟨idx / (m + 1),
            Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using List.mem_range.mp hidx)⟩
          ⟨idx % (m + 1), Nat.mod_lt _ (by omega)⟩
      suffices ∀ (h : List (TSym m)) (is : List {idx // idx ∈ List.range ((m + 1) * (m + 1))}),
          is.Nodup → (∀ iv ∈ is, sharpOf iv ∉ h) → IsLZ77Exhaustive h (is.map cellOf) by
        refine this (tHead m) _ (List.nodup_range.attach) fun ⟨idx, hidx⟩ _ hmem ↦ ?_
        simp [sharpOf, tHead, tCore] at hmem
      intro h is hnd habs
      induction is generalizing h with
      | nil => simp
      | cons iv rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, isLZ77Exhaustive_cons]
        refine ⟨fun _ hinf ↦ habs iv List.mem_cons_self
          (hinf.subset (by obtain ⟨idx, hidx⟩ := iv; simp [cellOf, sharpOf, tCell])), ?_⟩
        refine ih (h ++ cellOf iv) hnd.2 fun iv' hiv' hmem ↦ ?_
        rcases List.mem_append.mp hmem with hh | hc
        · exact habs iv' (List.mem_cons_of_mem iv hiv') hh
        · obtain ⟨idx, hidx⟩ := iv
          obtain ⟨idx', hidx'⟩ := iv'
          have hne_idx : idx' ≠ idx := fun heq ↦ by subst heq; exact hnd.1 hiv'
          simp only [cellOf, sharpOf, tCell, tCore, List.mem_append, List.mem_replicate,
            List.mem_singleton, reduceCtorEq, and_false, false_or, TSym.sharpCell.injEq,
            Fin.mk.injEq] at hc
          have h1 := Nat.div_add_mod idx (m + 1)
          have h2 := Nat.div_add_mod idx' (m + 1)
          rw [hc.1, hc.2] at h2
          omega

private def isSharpDelim {m : ℕ} : TSym m → Bool
  | .sharpHead => true
  | .sharpCell _ _ => true
  | _ => false

theorem lz77Complexity_tEdited (m : ℕ) :
    lz77Complexity (tEdited m) = lz77Complexity (tHead m) + 2 * (m + 1) ^ 2 := by
  rw [← lz77Complexity_tHeadEdited_eq m]
  set N := (m + 1) * (m + 1)
  have hN_eq : N = (m + 1) * (m + 1) := rfl
  let pairPhrases : {idx // idx ∈ List.range N} → List (List (TSym m)) :=
    fun ⟨idx, hidx⟩ ↦
      [tCore m (idx / (m + 1)) (idx % (m + 1)),
       [TSym.sharpCell
         ⟨idx / (m + 1),
           Nat.div_lt_of_lt_mul (by have := List.mem_range.mp hidx; nlinarith)⟩
         ⟨idx % (m + 1), Nat.mod_lt _ (by omega)⟩]]
  let ws₁ := lz77Parse (tHeadEdited m)
  let ws₂ := ((List.range N).attach.map pairPhrases).flatten
  have hfl_pair : ∀ iv : {idx // idx ∈ List.range N},
      (pairPhrases iv).flatten =
        tCell m
          ⟨iv.1 / (m + 1),
            Nat.div_lt_of_lt_mul (by have := List.mem_range.mp iv.2; nlinarith)⟩
          ⟨iv.1 % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
    rintro ⟨idx, hidx⟩
    simp [pairPhrases, tCell]
  have hfl : (ws₁ ++ ws₂).flatten = tEdited m := by
    rw [List.flatten_append, flatten_lz77Parse]
    congr 1
    dsimp only [ws₂, tGrid, N]
    induction (List.range ((m + 1) * (m + 1))).attach with
    | nil => rfl
    | cons iv rest ih => simp [List.flatten_append, hfl_pair, ih]
  have hlen_ws₂ : ∀ (is : List {idx // idx ∈ List.range N}),
      ((is.map pairPhrases).flatten).length = 2 * is.length := by
    intro is
    induction is with
    | nil => simp
    | cons iv rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons]
      have : (pairPhrases iv).length = 2 := rfl
      rw [this]
      omega
  have hlen : (ws₁ ++ ws₂).length = lz77Complexity (tHeadEdited m) + 2 * (m + 1) ^ 2 := by
    simp only [List.length_append, ws₁, ws₂, lz77Complexity_eq_length_lz77Parse, hlen_ws₂,
      List.length_attach, List.length_range, N]
    ring
  suffices lz77Parse (tEdited m) = ws₁ ++ ws₂ by
    rw [lz77Complexity_eq_length_lz77Parse, this, hlen]
  let prefixList (r : ℕ) (hr : r ≤ N) : List {idx // idx ∈ List.range N} :=
    (List.range r).attach.map fun ⟨idx, hidx⟩ ↦
      ⟨idx, List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp hidx) hr)⟩
  have hprefix_succ : ∀ r (hr : r + 1 ≤ N),
      prefixList (r + 1) hr = prefixList r (by omega) ++ [⟨r, List.mem_range.mpr (by omega)⟩] := by
    intro r hr
    apply List.ext_getElem
    · simp [prefixList]
    · intro k hk1 _
      simp only [prefixList, List.length_map, List.length_attach, List.length_range] at hk1
      by_cases hkr : k < r
      · rw [List.getElem_append_left (by simp [prefixList, hkr])]; simp [prefixList]
      · have hkeq : k = r := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp [prefixList])]; simp [prefixList]
  have hstep_all : ∀ r (hr : r ≤ N),
      IsLZ77History (tHeadEdited m) (((prefixList r hr).map pairPhrases).flatten) ∧
      IsLZ77Exhaustive [] (ws₁ ++ ((prefixList r hr).map pairPhrases).flatten) := by
    intro r hr
    induction r with
    | zero =>
      simp [prefixList, ws₁, isLZ77Exhaustive_lz77Parse]
    | succ r ih =>
      obtain ⟨hhist_r, hex_r⟩ := ih (by omega)
      let is_prev := prefixList r (by omega)
      let iv_r : {idx // idx ∈ List.range N} := ⟨r, List.mem_range.mpr (by omega)⟩
      rw [hprefix_succ r hr, List.map_append, List.map_singleton, List.flatten_append]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      set H_r : List (TSym m) := tHeadEdited m ++ ((is_prev.map pairPhrases).flatten).flatten
      have hdelim_Hr : ∀ u : List (TSym m),
          (∀ x ∈ u, isSharpDelim x = false) → (TSym.b ∈ u) →
          u <:+: H_r → ∃ idx < r, u <:+: tCore m (idx / (m + 1)) (idx % (m + 1)) := by
        intro u hu_nd hb_in hinf
        have hrec : ∀ (k : ℕ) (hk : k ≤ r),
            u <:+: tHeadEdited m ++
              (((prefixList k (hk.trans (by omega))).map pairPhrases).flatten).flatten →
            ∃ idx < k, u <:+: tCore m (idx / (m + 1)) (idx % (m + 1)) := by
          intro k hk
          induction k with
          | zero =>
            simp only [prefixList, List.range_zero, List.attach_nil, List.map_nil,
              List.flatten_nil, List.append_nil]
            intro hinf0
            exfalso
            have hmem := hinf0.subset hb_in
            simp [tHeadEdited] at hmem
          | succ k ihk =>
            intro hinf_k1
            rw [hprefix_succ k (hk.trans (by omega))] at hinf_k1
            simp only [List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_cons, List.flatten_nil, List.append_nil, hfl_pair] at hinf_k1
            let is_k := prefixList k (by omega)
            have hprev_end : ∃ X d_s,
                tHeadEdited m ++ ((is_k.map pairPhrases).flatten).flatten = X ++ [d_s] ∧
                  isSharpDelim d_s = true := by
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · refine ⟨List.replicate m TSym.a ++ [TSym.c] ++ List.replicate m TSym.a,
                  TSym.sharpHead, ?_, rfl⟩
                simp [is_k, prefixList, tHeadEdited, List.append_assoc]
              · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
                let is_k₀ := prefixList k₀ (by omega)
                refine ⟨tHeadEdited m ++ ((is_k₀.map pairPhrases).flatten).flatten ++
                    tCore m (k₀ / (m + 1)) (k₀ % (m + 1)),
                  TSym.sharpCell
                    ⟨k₀ / (m + 1), Nat.div_lt_of_lt_mul (by nlinarith)⟩
                    ⟨k₀ % (m + 1), Nat.mod_lt _ (by omega)⟩, ?_, rfl⟩
                dsimp only [is_k, is_k₀]
                rw [hprefix_succ k₀ (by omega)]
                simp [List.map_append, List.flatten_append, hfl_pair, tCell, List.append_assoc]
            have hinf_no_tail : u <:+:
                (tHeadEdited m ++ ((is_k.map pairPhrases).flatten).flatten) ++
                  tCore m (k / (m + 1)) (k % (m + 1)) := by
              have hinf_reassoc : u <:+:
                  ((tHeadEdited m ++ ((is_k.map pairPhrases).flatten).flatten) ++
                    tCore m (k / (m + 1)) (k % (m + 1))) ++
                    [TSym.sharpCell
                      ⟨k / (m + 1), Nat.div_lt_of_lt_mul (by nlinarith)⟩
                      ⟨k % (m + 1), Nat.mod_lt _ (by omega)⟩] ++ [] := by
                simpa only [tCell, List.append_assoc, List.append_nil] using hinf_k1
              have h1 := (isInfix_append_delim_iff (Y := []) hu_nd rfl).mp hinf_reassoc
              rcases h1 with hL | hnil
              · exact hL
              · simp only [List.infix_nil] at hnil
                subst hnil; simp at hb_in
            obtain ⟨X, d_s, hXeq, hd_s⟩ := hprev_end
            rw [hXeq] at hinf_no_tail
            have h2 := (isInfix_append_delim_iff hu_nd hd_s).mp hinf_no_tail
            rcases h2 with hX | hcore_k
            · have hprev_inf : u <:+: tHeadEdited m ++ ((is_k.map pairPhrases).flatten).flatten :=
                hXeq ▸ (hX.trans ⟨[], [d_s], by simp⟩)
              obtain ⟨idx, hlt_k, hinf_idx⟩ := ihk (by omega) hprev_inf
              exact ⟨idx, by omega, hinf_idx⟩
            · exact ⟨k, by omega, hcore_k⟩
        exact hrec r le_rfl hinf
      have hHr_end : ∃ X d_s, H_r = X ++ [d_s] ∧ d_s ∉ X := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · refine ⟨List.replicate m TSym.a ++ [TSym.c] ++ List.replicate m TSym.a,
            TSym.sharpHead, ?_, by simp⟩
          simp [H_r, is_prev, prefixList, tHeadEdited, List.append_assoc]
        · obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
          let is_r₀ := prefixList r₀ (by omega)
          let sh₀ : TSym m := TSym.sharpCell
            ⟨r₀ / (m + 1), Nat.div_lt_of_lt_mul (by nlinarith)⟩
            ⟨r₀ % (m + 1), Nat.mod_lt _ (by omega)⟩
          refine ⟨tHeadEdited m ++ ((is_r₀.map pairPhrases).flatten).flatten ++
            tCore m (r₀ / (m + 1)) (r₀ % (m + 1)), sh₀, ?_, ?_⟩
          · dsimp only [H_r, is_prev]
            rw [hprefix_succ r₀ (by omega)]
            simp [List.map_append, List.flatten_append, hfl_pair, tCell, List.append_assoc,
              is_r₀, sh₀]
          · intro hmem
            rcases List.mem_append.mp hmem with h1 | hc_mem
            · rcases List.mem_append.mp h1 with hhead | hmid
              · simp [sh₀, tHeadEdited] at hhead
              · simp only [is_r₀, prefixList, List.mem_flatten, List.mem_map, List.mem_attach,
                  true_and, Subtype.exists, Subtype.mk.injEq, List.mem_range] at hmid
                obtain ⟨_, ⟨_, ⟨_, _, ⟨j, hj_lt_r0, rfl⟩, rfl⟩, htr⟩, hq_mem⟩ := hmid
                simp only [pairPhrases, List.mem_cons, List.not_mem_nil, or_false] at htr
                rcases htr with rfl | rfl
                · simp [sh₀, tCore] at hq_mem
                · simp only [sh₀, List.mem_singleton, TSym.sharpCell.injEq, Fin.mk.injEq] at hq_mem
                  have hd1 := Nat.div_add_mod r₀ (m + 1)
                  have hd2 := Nat.div_add_mod j (m + 1)
                  nlinarith
            · simp [sh₀, tCore] at hc_mem
      have hhist_pair : IsLZ77History H_r (pairPhrases iv_r) := by
        dsimp only [pairPhrases, iv_r]
        rw [isLZ77History_cons]
        refine ⟨by simp [tCore], ?_, by simp [isLZ77History_cons]⟩
        set i := r / (m + 1)
        set j := r % (m + 1)
        rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
        · have hcore0 : (tCore m i j).dropLast = List.replicate i TSym.a := by
            rw [hj0, tCore, List.replicate_zero, List.append_nil, List.dropLast_concat]
          rw [hcore0]
          have hi_le : i ≤ m := by
            have : i < m + 1 := Nat.div_lt_of_lt_mul (by nlinarith)
            omega
          have hrep : List.replicate i (TSym.a (m := m)) <:+: List.replicate m TSym.a :=
            ⟨[], List.replicate (m - i) TSym.a,
              by rw [List.nil_append, ← List.replicate_add, Nat.add_sub_of_le hi_le]⟩
          exact hrep.trans ⟨[], [TSym.c] ++ List.replicate m TSym.a ++ [TSym.sharpHead] ++
            ((is_prev.map pairPhrases).flatten).flatten,
            by simp [H_r, tHeadEdited, List.append_assoc]⟩
        · obtain ⟨j₀, hj_eq⟩ : ∃ j₀, j = j₀ + 1 := ⟨j - 1, by omega⟩
          have hdrop : (tCore m i j).dropLast = tCore m i j₀ := by
            rw [hj_eq, tCore, List.replicate_succ', ← List.append_assoc, List.dropLast_concat,
              tCore]
          rw [hdrop]
          let r₀ := i * (m + 1) + j₀
          have hj₀_lt : j₀ < m + 1 := by
            have : j < m + 1 := Nat.mod_lt r (by omega)
            omega
          have hr_decomp : r = i * (m + 1) + (j₀ + 1) := by
            have hd := Nat.div_add_mod r (m + 1)
            dsimp only [i, j] at hj_eq ⊢
            linarith
          have hr₀_lt_r : r₀ < r := by dsimp only [r₀]; omega
          have hr₀_div : r₀ / (m + 1) = i := by
            dsimp only [r₀]
            rw [Nat.mul_comm i (m + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj₀_lt,
              Nat.add_zero]
          have hr₀_mod : r₀ % (m + 1) = j₀ := by
            dsimp only [r₀]
            rw [Nat.mul_comm i (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hj₀_lt]
          have hmem_prev : pairPhrases ⟨r₀, List.mem_range.mpr (by omega)⟩ ∈
              is_prev.map pairPhrases := by
            apply List.mem_map.mpr
            refine ⟨⟨r₀, List.mem_range.mpr (by omega)⟩, ?_, rfl⟩
            simp only [is_prev, prefixList, List.mem_map, List.mem_attach, true_and,
              Subtype.exists, List.mem_range]
            exact ⟨r₀, hr₀_lt_r, rfl⟩
          obtain ⟨s_pr, t_pr, hpr_eq⟩ := List.append_of_mem hmem_prev
          have hmid_inf : tCore m i j₀ <:+: ((is_prev.map pairPhrases).flatten).flatten := by
            rw [hpr_eq, List.flatten_append, List.flatten_cons, List.flatten_append]
            refine ⟨s_pr.flatten.flatten,
              [TSym.sharpCell
                ⟨r₀ / (m + 1), Nat.div_lt_of_lt_mul (by nlinarith)⟩
                ⟨r₀ % (m + 1), Nat.mod_lt _ (by omega)⟩] ++ t_pr.flatten.flatten, ?_⟩
            simp [pairPhrases, hr₀_div, hr₀_mod, List.append_assoc]
          exact hmid_inf.trans ⟨tHeadEdited m, [], by simp [H_r]⟩
      refine ⟨by rw [isLZ77History_append]; exact ⟨hhist_r, hhist_pair⟩, ?_⟩
      rw [← List.append_assoc]
      refine isLZ77Exhaustive_of_append [] (ws₁ ++ (is_prev.map pairPhrases).flatten)
        (pairPhrases iv_r) hex_r (fun _ p_pre p_last heq ↦ ?_) ?_
      · obtain ⟨X, d_s, hHr_X, hnotX⟩ := hHr_end
        have hfl_prev : (ws₁ ++ (is_prev.map pairPhrases).flatten).flatten = X ++ [d_s] := by
          rw [List.flatten_append, flatten_lz77Parse, ← hHr_X]
        have hne_all : ∀ q ∈ ws₁ ++ (is_prev.map pairPhrases).flatten, q ≠ [] := by
          intro q hmem
          rcases List.mem_append.mp hmem with hm1 | hm2
          · exact ne_nil_of_mem_lz77Parse hm1
          · simp only [List.mem_flatten, List.mem_map] at hm2
            obtain ⟨_, ⟨⟨j, _⟩, _, rfl⟩, htr⟩ := hm2
            simp only [pairPhrases, List.mem_cons, List.not_mem_nil, or_false] at htr
            rcases htr with rfl | rfl <;> simp [tCore]
        simpa using last_phrase_not_isInfix_of_fresh_last hfl_prev hnotX hne_all heq
      · have hfl_prev : [] ++ (ws₁ ++ (is_prev.map pairPhrases).flatten).flatten = H_r := by
          simp [ws₁, H_r, List.flatten_append, flatten_lz77Parse]
        rw [hfl_prev]
        dsimp only [pairPhrases, iv_r]
        rw [isLZ77Exhaustive_cons]
        refine ⟨fun _ hinf1 ↦ ?_, by simp⟩
        obtain ⟨idx, hidx_lt, hinf_idx⟩ := hdelim_Hr _
          (by
            intro x hx
            simp only [tCore, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
            rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> rfl)
          (by simp [tCore]) hinf1
        obtain ⟨hi_le, hj_le⟩ := tCore_isInfix_tCore_iff.mp hinf_idx
        have hd1 := Nat.div_add_mod r (m + 1)
        have hd2 := Nat.div_add_mod idx (m + 1)
        nlinarith
  obtain ⟨hhist_full, hex_full⟩ := hstep_all N le_rfl
  have hid : prefixList N le_rfl = (List.range N).attach := by
    apply List.ext_getElem <;> simp [prefixList]
  rw [hid] at hhist_full hex_full
  refine lz77Parse_eq_of_isLZ77Exhaustive hfl ?_ hex_full
  rw [isLZ77History_append, flatten_lz77Parse, List.nil_append]
  exact ⟨isLZ77History_lz77Parse _, hhist_full⟩

theorem tGrid_end_fresh (m : ℕ) :
    ∃ init,
      tGrid m = init ++ [TSym.sharpCell ⟨m, by omega⟩ ⟨m, by omega⟩] ∧
        TSym.sharpCell ⟨m, by omega⟩ ⟨m, by omega⟩ ∉ init := by
  set N := (m + 1) * (m + 1)
  have hN_eq : N = (m + 1) * (m + 1) := rfl
  have hN_pos : 0 < N := by positivity
  let is_last := (List.range (N - 1)).attach.map fun ⟨idx, hidx⟩ ↦
    (⟨idx, List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp hidx) (by omega))⟩ :
      {idx // idx ∈ List.range N})
  let iv_last : {idx // idx ∈ List.range N} := ⟨N - 1, List.mem_range.mpr (by omega)⟩
  have hsp : (List.range N).attach = is_last ++ [iv_last] := by
    apply List.ext_getElem
    · simp [is_last]; omega
    · intro z hz1 _
      simp only [List.length_attach, List.length_range] at hz1
      by_cases hlt : z < N - 1
      · rw [List.getElem_append_left (by simp [is_last, hlt])]; simp [is_last]
      · have hzeq : z = N - 1 := by omega
        subst hzeq
        rw [List.getElem_append_right (by simp [is_last])]; simp [is_last, iv_last]
  have hN_sub1 : N - 1 = m * (m + 1) + m := by
    have hmul : (m + 1) * (m + 1) = (m * (m + 1) + m) + 1 := by ring
    omega
  have hdiv_last : (N - 1) / (m + 1) = m := by
    rw [hN_sub1, Nat.mul_comm m (m + 1), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega : m < m + 1), Nat.add_zero]
  have hmod_last : (N - 1) % (m + 1) = m := by
    rw [hN_sub1, Nat.mul_comm m (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m < m + 1)]
  let cellFn : {idx // idx ∈ List.range N} → List (TSym m) := fun ⟨idx, hidx⟩ ↦
    tCell m
      ⟨idx / (m + 1), Nat.div_lt_of_lt_mul (by have := List.mem_range.mp hidx; nlinarith)⟩
      ⟨idx % (m + 1), Nat.mod_lt _ (by omega)⟩
  refine ⟨(is_last.map cellFn).flatten ++ tCore m m m, ?_, ?_⟩
  · change (List.map cellFn (List.range N).attach).flatten = _
    rw [hsp, List.map_append, List.map_singleton, List.flatten_append]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, cellFn, iv_last, tCell,
      List.append_assoc]
    simp [hdiv_last, hmod_last]
  · intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · simp only [is_last, List.mem_flatten, List.mem_map, List.mem_attach, true_and,
        Subtype.exists, Subtype.mk.injEq, List.mem_range] at h1
      obtain ⟨_, ⟨_, _, ⟨idx, hidx_lt, rfl⟩, rfl⟩, hblk⟩ := h1
      simp only [cellFn, tCell, tCore, List.mem_append, List.mem_replicate, List.mem_singleton,
        reduceCtorEq, and_false, false_or, TSym.sharpCell.injEq, Fin.mk.injEq] at hblk
      have hd := Nat.div_add_mod idx (m + 1)
      nlinarith
    · simp [tCore] at h2

private def encodeTSymNat (m : ℕ) : TSym m → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .sharpHead => 3
  | .sharpCell i j => 4 + i.1 * (m + 1) + j.1

private theorem encodeTSymNat_lt (m : ℕ) (x : TSym m) :
    encodeTSymNat m x < 4 + (m + 1) * (m + 1) := by
  rcases x with _ | _ | _ | _ | ⟨i, j⟩ <;> simp only [encodeTSymNat]
  · omega
  · omega
  · omega
  · omega
  · have hi : i.1 + 1 ≤ m + 1 := i.2
    have hj : j.1 < m + 1 := j.2
    nlinarith

/-- Injective encoding of `TSym m` into `Fin (4 + (m + 1) * (m + 1))`. -/
def encodeTSym (m : ℕ) (x : TSym m) : Fin (4 + (m + 1) * (m + 1)) :=
  ⟨encodeTSymNat m x, encodeTSymNat_lt m x⟩

theorem encodeTSym_injective (m : ℕ) : Function.Injective (encodeTSym m) := by
  intro x y h
  have hnat : encodeTSymNat m x = encodeTSymNat m y := Fin.mk.inj h
  rcases x with _ | _ | _ | _ | ⟨i₁, j₁⟩ <;>
    rcases y with _ | _ | _ | _ | ⟨i₂, j₂⟩ <;>
    simp only [encodeTSymNat] at hnat
  · rfl
  · omega
  · omega
  · omega
  · nlinarith
  · omega
  · rfl
  · omega
  · omega
  · nlinarith
  · omega
  · omega
  · rfl
  · omega
  · nlinarith
  · omega
  · omega
  · omega
  · rfl
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · have hj1 : j₁.1 < m + 1 := j₁.2
    have hj2 : j₂.1 < m + 1 := j₂.2
    have hi_eq : i₁.1 = i₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : i₁.1 + 1 ≤ i₂.1 := hlt
        nlinarith
      · have : i₂.1 + 1 ≤ i₁.1 := hgt
        nlinarith
    exact congrArg₂ TSym.sharpCell (Fin.ext hi_eq) (Fin.ext (by nlinarith))

/-- `tWord m` ends with a fresh delimiter `TSym.sharpCell ⟨m, _⟩ ⟨m, _⟩`. -/
theorem tWord_end_fresh (m : ℕ) :
    ∃ u_init sym, tWord m = u_init ++ [sym] ∧ sym ∉ u_init := by
  obtain ⟨g_init, hg_eq, hg_not⟩ := tGrid_end_fresh m
  refine ⟨tHead m ++ g_init, TSym.sharpCell ⟨m, by omega⟩ ⟨m, by omega⟩, ?_, ?_⟩
  · simp [tWord, hg_eq, List.append_assoc]
  · intro hmem
    rcases List.mem_append.mp hmem with hh | hg
    · simp [tHead, tCore] at hh
    · exact hg_not hg

/-- `tEdited m` ends with a fresh delimiter `TSym.sharpCell ⟨m, _⟩ ⟨m, _⟩`. -/
theorem tEdited_end_fresh (m : ℕ) :
    ∃ u_init sym, tEdited m = u_init ++ [sym] ∧ sym ∉ u_init := by
  obtain ⟨g_init, hg_eq, hg_not⟩ := tGrid_end_fresh m
  refine ⟨tHeadEdited m ++ g_init, TSym.sharpCell ⟨m, by omega⟩ ⟨m, by omega⟩, ?_, ?_⟩
  · simp [tEdited, hg_eq, List.append_assoc]
  · intro hmem
    rcases List.mem_append.mp hmem with hh | hg
    · simp [tHeadEdited] at hh
    · exact hg_not hg

end Papers.arxiv_2602_19649
