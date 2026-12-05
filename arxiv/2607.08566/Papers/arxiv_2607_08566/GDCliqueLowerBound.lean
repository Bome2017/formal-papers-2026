module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.GDCliqueWrappers
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Theorem 11 (GD-String Indexing Lower Bound under `$k$-Clique`)

This module proves **Theorem 11** (`main.tex:384-401`) of Estéban Gabory, *Algorithms and Indexing
Lower Bounds for Variable String Matching* (`arXiv:2607.08566`):

* `gdCliqueDeciderCode` / `gdCliqueDeciderOfIndex`: unconditionally constructs a uniform
  `WordRAMDecider (HasKClique k) GraphInput.enc` from any `WordRAMOnlineIndex` for GD-string
  pattern matching (`GDString.toEDString.Occurs`) whose index footprint fits in a polynomial cap,
  partitioning the `n` neighborhood subgraphs `G_v` into `⌈n / g⌉` groups of size
  `g = max 1 ⌊n^{1/q}⌋` (`gdGroupSize n q`) and querying every `(k - 2)`-clique pattern `P_S`
  against each group's GD index via `gd_neighbor_group_equiv` (**Lemma 9** / **Corollary 10**).
* **Theorem 11** (`theorem_gd_indexing_kclique_lower_bound`, `main.tex:384-401`): assuming
  `KCliqueConjecture C` (**Conjecture 8**), no combinatorial (`C`-class) Word-RAM index for
  GD-string matching preprocesses `T` in polynomial time `O((T.size + 1)^b)` and answers queries
  in time `O((T.length + 1)^d * (P.length + 1)^{1 - ε} + (P.length + 1))` for any constants
  `b, d` and `ε > 0`.

## Main definitions

* `Papers.arxiv_2607_08566.gdCliqueDeciderCode`: verified Word-RAM `$k$-clique` reduction
  combining `gdSetupPrefixCode`, `gdGroupPreCode`, `gdBodyPreCode`, and a GD-string index's
  `prepCode` and `queryCode`.
* `Papers.arxiv_2607_08566.gdCliqueDeciderOfIndex`: unconditional `WordRAMDecider (HasKClique k)`
  derived from any GD-string `WordRAMOnlineIndex` obeying a polynomial space cap.

## Main results

* `Papers.arxiv_2607_08566.theorem_gd_indexing_kclique_lower_bound`: **Theorem 11**
  (`main.tex:384-401`).
* `Papers.arxiv_2607_08566.theorem_gd_indexing_kclique_lower_bound_bare`: bare-exponent form
  (`O(N^b)` preprocessing and `O(n^d * m^{1 - ε} + m)` query time).

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
* K. Bringmann, M. Künnemann, and A. Abboud, *A dichotomy for regular expression membership
  testing*, FOCS 2016.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-! ### 1. Uniform pattern and group-text catalogs -/

private def gdListMax (ws : List ℕ) : ℕ :=
  ws.foldr max 0

private theorem le_gdListMax {ws : List ℕ} {v : ℕ} (hv : v ∈ ws) : v ≤ gdListMax ws := by
  induction ws with
  | nil => simp at hv
  | cons a rest ih =>
    simp only [gdListMax, List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

private theorem le_gdFoldr_max {α : Type*} (f : α → ℕ) {ls : List α} {a : α} (ha : a ∈ ls) :
    f a ≤ ls.foldr (fun x acc ↦ max (f x) acc) 0 := by
  induction ls with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

/-- All length-`r` GD clique patterns `gdCliquePattern n S` over base-`n` indices `0 .. n^r - 1`. -/
private def gdAllPats (n r : ℕ) : List (List ℕ) :=
  if hn : 0 < n then
    (List.range (n ^ r)).map fun it ↦ gdCliquePattern n (gdTupleFin n r it hn)
  else []

private theorem mem_gdAllPats {n r it : ℕ} (hn : 0 < n) (hit : it < n ^ r) :
    gdCliquePattern n (gdTupleFin n r it hn) ∈ gdAllPats n r := by
  unfold gdAllPats
  simp only [hn, ↓reduceDIte, List.mem_map, List.mem_range]
  exact ⟨it, hit, rfl⟩

/-- All grouped neighborhood GD texts built across `grp = 0 .. gdGroupCount G.dim q - 1`. -/
private def gdAllGroupTexts (G : GraphInput) (k q : ℕ) : List (GDString ℕ) :=
  (List.range (gdGroupCount G.dim q)).map fun grp ↦
    gdGroupText G k (grp * gdGroupSize G.dim q)
      (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q))

private theorem mem_gdAllGroupTexts (G : GraphInput) {k q grp : ℕ}
    (hgrp : grp < gdGroupCount G.dim q) :
    gdGroupText G k (grp * gdGroupSize G.dim q)
      (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q)) ∈
      gdAllGroupTexts G k q := by
  unfold gdAllGroupTexts
  simp only [List.mem_map, List.mem_range]
  exact ⟨grp, hgrp, rfl⟩

/-! ### 2. `gdCliqueDeciderCode` -/

/-- Verified Word-RAM `$k$-clique` reduction program built from a GD-string index's preprocessing
code `prepCode` and query code `queryCode` (`main.tex:388-400`). -/
def gdCliqueDeciderCode (k q spaceCoeff spaceExp : ℕ) {rPrep rQuery : ℕ}
    (hrP : 3 ≤ rPrep) (hrQ : 5 ≤ rQuery)
    (prepCode : Code .standard rPrep) (queryCode : Code .standard rQuery) :
    Code .standard (54 + rPrep + rQuery) :=
  let fHost : Fin 54 → Fin (54 + rPrep + rQuery) := fun i ↦ ⟨i.val, by omega⟩
  .seq ((gdSetupPrefixCode k q spaceCoeff spaceExp).rename fHost)
  (.seq (.loop (.lt ⟨18, by omega⟩ ⟨17, by omega⟩)
          (.seq ((gdGroupPreCode k).rename fHost)
          (.seq (gdCallPrepCode rPrep rQuery hrP prepCode)
          (.seq (.loop (.lt ⟨11, by omega⟩ ⟨10, by omega⟩)
                  (.seq (gdBodyPreCode.rename fHost)
                        (gdBodyPostCode rPrep rQuery hrQ queryCode)))
          (.seq (.op (.const ⟨19, by omega⟩ 1))
                (.op (.bin .add ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨19, by omega⟩)))))))
        (.op (.copy ⟨0, by omega⟩ ⟨12, by omega⟩)))

/-! ### 3. Unconditional `gdCliqueDeciderOfIndex` and **Theorem 11** -/

/-- Maximum preprocessing time across all vertex-group GD texts for `(G, k, q)`. -/
def gdMaxPrepTime {tPrep : GDString ℕ → ℕ} (k q : ℕ) (G : GraphInput) : ℕ :=
  (gdAllGroupTexts G k q).foldr (fun T acc ↦ max (tPrep T) acc) 0

/-- Maximum query time across all `(group text, (k - 2)-tuple pattern)` pairs for `(G, k, q)`. -/
def gdMaxQTime {tQuery : GDString ℕ → List ℕ → ℕ} (k q : ℕ) (G : GraphInput) : ℕ :=
  (gdAllGroupTexts G k q).foldr
    (fun T acc ↦ max ((gdAllPats G.dim (k - 2)).foldr (fun P acc' ↦ max (tQuery T P) acc') 0) acc) 0

private def gdMaxTextLen (k q : ℕ) (G : GraphInput) : ℕ :=
  (gdAllGroupTexts G k q).foldr (fun T acc ↦ max (encGDStringNat T).length acc) 0

private def gdMaxQWorkSpace {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    (k q : ℕ) (G : GraphInput) : ℕ :=
  (gdAllGroupTexts G k q).foldr
    (fun T acc ↦ max ((gdAllPats G.dim (k - 2)).foldr
      (fun P acc' ↦ max (idx.workSpace T P) acc') 0) acc) 0

private def gdMaxPrepWB {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    (k q : ℕ) (G : GraphInput) : ℕ :=
  (gdAllGroupTexts G k q).foldr (fun T acc ↦ max (idx.prepWordBound T) acc) 0

private def gdMaxQWB {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    (k q : ℕ) (G : GraphInput) : ℕ :=
  (gdAllGroupTexts G k q).foldr
    (fun T acc ↦ max ((gdAllPats G.dim (k - 2)).foldr
      (fun P acc' ↦ max (idx.queryWordBound T P) acc') 0) acc) 0

private def gdMaxTextVal (k q : ℕ) (G : GraphInput) : ℕ :=
  (gdAllGroupTexts G k q).foldr (fun T acc ↦ max (gdListMax (encGDStringNat T)) acc) 0

private def gdMaxPatVal (k : ℕ) (G : GraphInput) : ℕ :=
  (gdAllPats G.dim (k - 2)).foldr (fun P acc ↦ max (gdListMax (encWordNat P)) acc) 0

/-- Explicit Word-RAM instruction bound of `gdCliqueDeciderOfIndex`. -/
def gdCliqueDeciderTime (k q spaceExp : ℕ)
    {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ} (G : GraphInput) : ℕ :=
  4 * spaceExp + 4 * k + (G.dim + 1) * (q * 4 + 16) + 90 +
  gdGroupCount G.dim q * (
    gdGroupSize G.dim q *
      (16 * (k + 1) * (G.dim + 1) ^ 3 + 90 * (k + 1) * (G.dim + 1) ^ 2 + 60 * (k + 1) + 80) +
    60 + gdMaxPrepTime (tPrep := tPrep) k q G +
    G.dim ^ (k - 2) * (7 * k * G.dim + 20 * k * k + 60 * k + 100 +
      gdMaxQTime (tQuery := tQuery) k q G))

/-- Unconditional reduction (`main.tex:388-400`): any `WordRAMOnlineIndex` for GD-string matching
whose index footprint on every grouped neighborhood text fits inside `spaceCoeff * (G.dim + 1) ^
spaceExp` yields a verified `WordRAMDecider (HasKClique k) GraphInput.enc` running in time
`gdCliqueDeciderTime k q spaceExp G`. -/
def gdCliqueDeciderOfIndex {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    {k q spaceCoeff spaceExp : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) (hsc : 1 ≤ spaceCoeff)
    (hSpace : ∀ (G : GraphInput) (vStart vLen : ℕ), vStart + vLen ≤ G.dim →
      idx.idxSpace (gdGroupText G k vStart vLen) ≤ spaceCoeff * (G.dim + 1) ^ spaceExp) :
    WordRAMDecider (HasKClique k) GraphInput.enc
      (gdCliqueDeciderTime k q spaceExp (tPrep := tPrep) (tQuery := tQuery)) where
  r := 54 + idx.rPrep + idx.rQuery
  hr := by omega
  code := gdCliqueDeciderCode k q spaceCoeff spaceExp idx.hrPrep idx.hrQuery idx.prepCode
    idx.queryCode
  randFree := by
    have hs := gdSetupPrefixCode_isRandFree k q spaceCoeff spaceExp
    have hg := gdGroupPreCode_isRandFree k
    have hb := gdBodyPreCode_isRandFree
    have hp := gdCallPrepCode_isRandFree (rQuery := idx.rQuery) idx.hrPrep idx.prep_randFree
    have hq' := gdBodyPostCode_isRandFree (rPrep := idx.rPrep) idx.hrQuery idx.query_randFree
    simp [gdCliqueDeciderCode, Code.IsRandFree, code_isRandFree_rename, hs, hg, hb, hp, hq']
  noWidth := by
    have hs := gdSetupPrefixCode_noWidth k q spaceCoeff spaceExp
    have hg := gdGroupPreCode_noWidth k
    have hb := gdBodyPreCode_noWidth
    have hp := gdCallPrepCode_noWidth (rQuery := idx.rQuery) idx.hrPrep idx.prep_noWidth
    have hq' := gdBodyPostCode_noWidth (rPrep := idx.rPrep) idx.hrQuery idx.query_noWidth
    simp [gdCliqueDeciderCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
      hs, hg, hb, hp, hq']
  workSpace := fun G ↦
    (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 + gdMaxTextLen k q G +
      spaceCoeff * (G.dim + 1) ^ spaceExp + gdMaxQWorkSpace idx k q G
  wordBound := fun G ↦
    G.dim ^ (k - 2) + (G.dim + 2) ^ q + 2 * G.dim + 4 * k + q + spaceCoeff + spaceExp +
      gdMaxPrepWB idx k q G + gdMaxQWB idx k q G + gdMaxTextVal k q G + gdMaxPatVal k G + 30
  exec := fun G w inBase workBase x hr0 _ hr2 hG hin hfit _ ↦ by
    have hrP := idx.hrPrep
    have hrQ := idx.hrQuery
    let fHost : Fin 54 → Fin (54 + idx.rPrep + idx.rQuery) := fun i ↦ ⟨i.val, by omega⟩
    have hfHost_inj : Function.Injective fHost := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [fHost] at this; omega)
    set n := G.dim
    set g := gdGroupSize n q
    set ng := gdGroupCount n q
    set patSpace := (k - 1) * n + 3 * (k - 2) + 1
    set patBase := workBase + (k - 2)
    set outBase := patBase + patSpace
    set textBase := outBase + 1
    set cap := spaceCoeff * (n + 1) ^ spaceExp
    have hfit_raw : Fits w (workBase + ((k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 +
        gdMaxTextLen k q G + spaceCoeff * (G.dim + 1) ^ spaceExp + gdMaxQWorkSpace idx k q G) +
        (G.dim ^ (k - 2) + (G.dim + 2) ^ q + 2 * G.dim + 4 * k + q + spaceCoeff + spaceExp +
        gdMaxPrepWB idx k q G + gdMaxQWB idx k q G + gdMaxTextVal k q G + gdMaxPatVal k G + 30) +
        1) := hfit
    have hfit_set : Fits w (workBase + ((k - 2) + patSpace + 1 + gdMaxTextLen k q G + cap +
        gdMaxQWorkSpace idx k q G) + (n ^ (k - 2) + (n + 2) ^ q + 2 * n + 4 * k + q + spaceCoeff +
        spaceExp + gdMaxPrepWB idx k q G + gdMaxQWB idx k q G + gdMaxTextVal k q G +
        gdMaxPatVal k G + 30) + 1) := hfit
    -- Step 1: host setup (`gdSetupPrefixCode`)
    obtain ⟨x1, hx1_exec, hx1_post, _⟩ :=
      ExecWithin.rename_post hfHost_inj
        (gdSetupPrefixCode_exec G (k := k) (q := q) (spaceExp := spaceExp) hk hq hsc (w := w)
          (inBase := inBase) (workBase := workBase) (x := x.comap fHost)
          (by simpa [Data.comap, fHost] using hr0)
          (by simpa [Data.comap, fHost] using hr2)
          (by simpa [Data.comap_mem] using hG) (hfit_raw.of_le (by clear * -; omega)))
    obtain ⟨hx1_1, hx1_2, hx1_3, hx1_4, hx1_5, hx1_6, hx1_8, hx1_10, hx1_12, hx1_13, hx1_16,
      hx1_17, hx1_18, hx1_mem⟩ := hx1_post
    have hx1_G : MemHolds x1.mem inBase G.enc := by
      have hm : x1.mem = x.mem := by simpa [Data.comap_mem] using hx1_mem
      rwa [hm]
    have hx1_18' : x1.regs ⟨18, by omega⟩ = 0 := by simpa [Data.comap, fHost] using hx1_18
    -- Step 2: outer loop over vertex groups `grp = 0 .. ng - 1`
    let OuterInv : ℕ → Data (54 + idx.rPrep + idx.rQuery) → Prop := fun gIdx u ↦
      u.regs ⟨1, by omega⟩ = cap ∧ u.regs ⟨2, by omega⟩ = workBase ∧ u.regs ⟨3, by omega⟩ = n ∧
      u.regs ⟨4, by omega⟩ = patBase ∧ u.regs ⟨5, by omega⟩ = outBase ∧
      u.regs ⟨6, by omega⟩ = textBase ∧ u.regs ⟨8, by omega⟩ = inBase ∧
      u.regs ⟨10, by omega⟩ = n ^ (k - 2) ∧ u.regs ⟨13, by omega⟩ = k - 2 ∧
      u.regs ⟨16, by omega⟩ = g ∧ u.regs ⟨17, by omega⟩ = ng ∧
      u.regs ⟨12, by omega⟩ ≤ 1 ∧
      (u.regs ⟨12, by omega⟩ = 1 ↔ ∃ grp < gIdx, ∃ it < n ^ (k - 2), ∃ hn : 0 < n,
        G.toSimpleGraph.IsNClique (k - 2) (gdTupleFin n (k - 2) it hn).toFinset ∧
        (gdGroupText G k (grp * g) (min g (n - grp * g))).toEDString.Occurs
          (gdCliquePattern n (gdTupleFin n (k - 2) it hn))) ∧
      MemHolds u.mem inBase G.enc
    let grpTime : ℕ :=
      g * (16 * (k + 1) * (n + 1) ^ 3 + 90 * (k + 1) * (n + 1) ^ 2 + 60 * (k + 1) + 80) +
      54 + gdMaxPrepTime (tPrep := tPrep) k q G +
      n ^ (k - 2) * (7 * k * n + 20 * k * k + 60 * k + 100 +
        gdMaxQTime (tQuery := tQuery) k q G)
    have houter := ExecWithin.loop_count (B := .standard) (w := w) (N := ng) (T := grpTime)
      (index := ⟨18, by omega⟩) (limit := ⟨17, by omega⟩)
      (body := .seq ((gdGroupPreCode k).rename fHost)
        (.seq (gdCallPrepCode idx.rPrep idx.rQuery idx.hrPrep idx.prepCode)
        (.seq (.loop (.lt ⟨11, by omega⟩ ⟨10, by omega⟩)
                (.seq (gdBodyPreCode.rename fHost)
                      (gdBodyPostCode idx.rPrep idx.rQuery idx.hrQuery idx.queryCode)))
        (.seq (.op (.const ⟨19, by omega⟩ 1))
              (.op (.bin .add ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨19, by omega⟩))))))
      OuterInv (fun u hu ↦ hu.2.2.2.2.2.2.2.2.2.2.1)
      (fun u hu hgrp ↦ by
        obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6, hu8, hu10, hu13, hu16, hu17, hu12le, hu12iff, huG⟩ :=
          hu
        set grp := u.regs ⟨18, by omega⟩
        set vStart := grp * g
        set vLen := min g (n - vStart)
        set T := gdGroupText G k vStart vLen
        set textLen := (encGDStringNat T).length
        set idxBase := textBase + textLen
        set qWorkBase := idxBase + cap
        have hvlt : vStart < n := gdGroupCount_start_lt hq hgrp
        have hslice : vStart + vLen ≤ n := by dsimp only [vLen]; clear * - hvlt; omega
        have hTmem : T ∈ gdAllGroupTexts G k q := mem_gdAllGroupTexts G hgrp
        have hTLen_le : textLen ≤ gdMaxTextLen k q G :=
          le_gdFoldr_max (fun U ↦ (encGDStringNat U).length) hTmem
        have hTPrep_le : tPrep T ≤ gdMaxPrepTime (tPrep := tPrep) k q G :=
          le_gdFoldr_max tPrep hTmem
        have hTPWB_le : idx.prepWordBound T ≤ gdMaxPrepWB idx k q G :=
          le_gdFoldr_max idx.prepWordBound hTmem
        have hTsp_le : idx.idxSpace T ≤ cap := hSpace G vStart vLen hslice
        have hT_vals : ∀ v ∈ encGDStringNat T, Fits w v := fun v hv ↦ by
          have h1 : v ≤ gdListMax (encGDStringNat T) := le_gdListMax hv
          have h2 : gdListMax (encGDStringNat T) ≤ gdMaxTextVal k q G :=
            le_gdFoldr_max (fun U ↦ gdListMax (encGDStringNat U)) hTmem
          exact hfit_set.of_le (by clear * - h1 h2; omega)
        -- 2a. Build group text (`gdGroupPreCode`)
        obtain ⟨u1, hu1_exec, hu1_post, _⟩ :=
          ExecWithin.rename_post hfHost_inj
            (gdGroupPreCode_exec G hk hq hgrp (w := w) (inBase := inBase) (workBase := workBase)
              (patBase := patBase) (outBase := outBase) (textBase := textBase) (idxSpaceCap := cap)
              (total := n ^ (k - 2)) (found := u.regs ⟨12, by omega⟩) (x := u.comap fHost)
              (by simpa [Data.comap, fHost] using hu1) (by simpa [Data.comap, fHost] using hu2)
              (by simpa [Data.comap, fHost] using hu3) (by simpa [Data.comap, fHost] using hu4)
              (by simpa [Data.comap, fHost] using hu5) (by simpa [Data.comap, fHost] using hu6)
              (by simpa [Data.comap, fHost] using hu8) (by simpa [Data.comap, fHost] using hu10)
              rfl (by simpa [Data.comap, fHost] using hu13)
              (by simpa [Data.comap, fHost] using hu16)
              (by simpa [Data.comap, fHost] using hu17) rfl
              (by simpa [Data.comap_mem] using huG)
              (Nat.le_trans hin (Nat.le_trans
                (Nat.le_trans (Nat.le_add_right _ (k - 2)) (Nat.le_add_right _ patSpace))
                (Nat.le_add_right _ 1)))
              (hfit_set.of_le (by
                have htl : (encGDStringNat (gdGroupText G k (grp * gdGroupSize G.dim q)
                    (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q)))).length =
                    textLen := rfl
                have hnd : G.dim = n := rfl
                rw [htl, hnd]
                have htb : textBase = workBase + (k - 2) + patSpace + 1 := rfl
                rw [htb]; clear * - hTLen_le; omega)))
        obtain ⟨hu1_1, hu1_2, hu1_3, hu1_4, hu1_5, hu1_6, hu1_7, hu1_8, hu1_9, hu1_10, hu1_11,
          hu1_12, hu1_13, hu1_14, hu1_16, hu1_17, hu1_18, hu1_T, hu1_mfr⟩ := hu1_post
        have hu1_G : MemHolds u1.mem inBase G.enc :=
          huG.of_eq_on fun a _ ha2 ↦ by
            have hlt_tb : a < textBase := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha2 hin)
              (Nat.le_trans
                (Nat.le_trans (Nat.le_add_right _ (k - 2)) (Nat.le_add_right _ patSpace))
                (Nat.le_add_right _ 1))
            have h := hu1_mfr a (fun ⟨hge, _⟩ ↦ Nat.not_le_of_lt hlt_tb hge)
            simpa [Data.comap_mem] using h
        -- 2b. Preprocess group text (`gdCallPrepCode`)
        obtain ⟨u2, hu2_exec, hu2_host, hu2_rep, hu2_mfr⟩ :=
          gdCallPrepCode_exec idx T (w := w) (textBase := textBase) (idxBase := idxBase) (x := u1)
            (by simpa [Data.comap, fHost] using hu1_6)
            (by simpa [Data.comap, fHost] using hu1_7)
            (by simpa [Data.comap, fHost] using hu1_14)
            (by simpa [Data.comap_mem] using hu1_T) (Or.inl (le_refl _))
            (hfit_set.of_le (by
              have h1 : textBase + textLen ≤ idxBase + cap := Nat.le_add_right _ _
              have h2 : idxBase + idx.idxSpace T ≤ idxBase + cap := Nat.add_le_add_left hTsp_le _
              have h3 : max (textBase + textLen) (idxBase + idx.idxSpace T) ≤ idxBase + cap :=
                max_le h1 h2
              have h4 : idxBase + cap = workBase + (k - 2) + patSpace + 1 + textLen + cap := rfl
              rw [h4] at h3; clear * - h3 hTLen_le hTPWB_le; omega)) hT_vals
        have hu2_G : MemHolds u2.mem inBase G.enc :=
          hu1_G.of_eq_on fun a _ ha2 ↦ by
            have hlt_ib : a < idxBase := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha2 hin)
              (Nat.le_trans
                (Nat.le_trans (Nat.le_add_right _ (k - 2)) (Nat.le_add_right _ patSpace))
                (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ textLen)))
            exact hu2_mfr a (fun ⟨h, _⟩ ↦ Nat.not_le_of_lt hlt_ib h)
        -- 2c. Inner loop over all `(k - 2)`-tuples `it = 0 .. n^(k - 2) - 1`
        let InnerInv : ℕ → Data (54 + idx.rPrep + idx.rQuery) → Prop := fun j z ↦
          z.regs ⟨1, by omega⟩ = cap ∧ z.regs ⟨2, by omega⟩ = workBase ∧ z.regs ⟨3, by omega⟩ = n ∧
          z.regs ⟨4, by omega⟩ = patBase ∧ z.regs ⟨5, by omega⟩ = outBase ∧
          z.regs ⟨6, by omega⟩ = textBase ∧ z.regs ⟨7, by omega⟩ = idxBase ∧
          z.regs ⟨8, by omega⟩ = inBase ∧ z.regs ⟨9, by omega⟩ = qWorkBase ∧
          z.regs ⟨10, by omega⟩ = n ^ (k - 2) ∧ z.regs ⟨13, by omega⟩ = k - 2 ∧
          z.regs ⟨16, by omega⟩ = g ∧ z.regs ⟨17, by omega⟩ = ng ∧ z.regs ⟨18, by omega⟩ = grp ∧
          z.regs ⟨12, by omega⟩ ≤ 1 ∧
          (z.regs ⟨12, by omega⟩ = 1 ↔ u.regs ⟨12, by omega⟩ = 1 ∨
            ∃ it < j, ∃ hn : 0 < n,
              G.toSimpleGraph.IsNClique (k - 2) (gdTupleFin n (k - 2) it hn).toFinset ∧
              T.toEDString.Occurs (gdCliquePattern n (gdTupleFin n (k - 2) it hn))) ∧
          MemHolds z.mem inBase G.enc ∧ (T, idxBase, z.mem) ∈ idx.rep
        have hu2_11 : u2.regs ⟨11, by omega⟩ = 0 := by
          rw [hu2_host ⟨11, by decide⟩]; simpa [Data.comap, fHost] using hu1_11
        have hinner := ExecWithin.loop_count (B := .standard) (w := w) (N := n ^ (k - 2))
          (T := 7 * k * n + 20 * k * k + 60 * k + 96 + gdMaxQTime (tQuery := tQuery) k q G)
          (index := ⟨11, by omega⟩) (limit := ⟨10, by omega⟩)
          (body := .seq (gdBodyPreCode.rename fHost)
            (gdBodyPostCode idx.rPrep idx.rQuery idx.hrQuery idx.queryCode))
          InnerInv (fun z hz ↦ hz.2.2.2.2.2.2.2.2.2.1)
          (fun z hz hit ↦ by
            obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz13, hz16, hz17, hz18,
              hz12le, hz12iff, hzG, hzRep⟩ := hz
            set it := z.regs ⟨11, by omega⟩
            have hn : 0 < n := by
              by_contra h
              have h0 : n = 0 := by clear * - h; omega
              rw [h0, zero_pow (by clear * - hk; omega)] at hit; exact Nat.not_lt_zero _ hit
            set S := gdTupleFin n (k - 2) it hn
            set P := gdCliquePattern n S
            have hPmem : P ∈ gdAllPats n (k - 2) := mem_gdAllPats hn hit
            have hqt_le : tQuery T P ≤ gdMaxQTime (tQuery := tQuery) k q G :=
              le_trans (le_gdFoldr_max (tQuery T) hPmem)
                (le_gdFoldr_max (fun U ↦ (gdAllPats n (k - 2)).foldr
                  (fun Q acc ↦ max (tQuery U Q) acc) 0) hTmem)
            have hqw_le : idx.workSpace T P ≤ gdMaxQWorkSpace idx k q G :=
              le_trans (le_gdFoldr_max (idx.workSpace T) hPmem)
                (le_gdFoldr_max (fun U ↦ (gdAllPats n (k - 2)).foldr
                  (fun Q acc ↦ max (idx.workSpace U Q) acc) 0) hTmem)
            have hqb_le : idx.queryWordBound T P ≤ gdMaxQWB idx k q G :=
              le_trans (le_gdFoldr_max (idx.queryWordBound T) hPmem)
                (le_gdFoldr_max (fun U ↦ (gdAllPats n (k - 2)).foldr
                  (fun Q acc ↦ max (idx.queryWordBound U Q) acc) 0) hTmem)
            have hP_vals : ∀ v ∈ encWordNat P, Fits w v := fun v hv ↦ by
              have h1 : v ≤ gdListMax (encWordNat P) := le_gdListMax hv
              have h2 : gdListMax (encWordNat P) ≤ gdMaxPatVal k G :=
                le_gdFoldr_max (fun Q ↦ gdListMax (encWordNat Q)) hPmem
              exact hfit_set.of_le (by clear * - h1 h2; omega)
            obtain ⟨z2, hz2_exec, hz2_1, hz2_2, hz2_3, hz2_4, hz2_5, hz2_6, hz2_7, hz2_8, hz2_9,
              hz2_10, hz2_11, hz2_13, hz2_16, hz2_17, hz2_18, hz2_12le, hz2_12iff, hz2_G,
              hz2_rep⟩ :=
              gdCliqueInnerStep_exec idx G T
                (maxQT := gdMaxQTime (tQuery := tQuery) k q G)
                (maxQW := gdMaxQWorkSpace idx k q G)
                (maxQWB := gdMaxQWB idx k q G)
                hk hn hit hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 rfl hz13 hz16 hz17 hz18
                hz12le hzG hin hzRep hTsp_le hqt_le hqw_le hqb_le
                (hfit_raw.of_le (by
                  have hlt' : it < G.dim ^ (k - 2) := hit
                  have h1 := le_max_left it
                    (workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1))
                  have h2 := le_max_right it
                    (workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1))
                  clear * - hlt' h1 h2; omega))
                (hfit_set.of_le (by
                  have hnd : G.dim = n := rfl
                  rw [hnd]; clear * - hTLen_le; omega))
                (hfit_set.of_le (by clear * - hit; omega)) hP_vals
            refine ⟨z2, hz2_exec, ⟨hz2_1, hz2_2, hz2_3, hz2_4, hz2_5, hz2_6, hz2_7, hz2_8, hz2_9,
              hz2_10, hz2_13, hz2_16, hz2_17, hz2_18, hz2_12le, ?_, hz2_G, hz2_rep⟩, hz2_11⟩
            rw [hz2_12iff, hz12iff]
            constructor
            · rintro ((hprev | ⟨it', hit', hn', hcl', hocc'⟩) | ⟨hcl, hocc⟩)
              · exact Or.inl hprev
              · exact Or.inr ⟨it', Nat.lt_succ_of_lt hit', hn', hcl', hocc'⟩
              · exact Or.inr ⟨it, Nat.lt_succ_self it, hn, hcl, hocc⟩
            · rintro (hprev | ⟨it', hit', hn', hcl', hocc'⟩)
              · exact Or.inl (Or.inl hprev)
              · by_cases heq : it' = it
                · subst heq; exact Or.inr ⟨hcl', hocc'⟩
                · exact Or.inl (Or.inr ⟨it', Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hit') heq,
                    hn', hcl', hocc'⟩))
          (x := u2)
          (by rw [hu2_11]; exact Nat.zero_le _)
          (by
            have hk2 : ∀ (i : Fin 54) {v}, (u1.comap fHost).regs i = v →
                u2.regs ⟨i.val, by omega⟩ = v := fun i _ h ↦ by
              rw [hu2_host i]; simpa [Data.comap, fHost] using h
            exact ⟨hk2 ⟨1, by decide⟩ hu1_1, hk2 ⟨2, by decide⟩ hu1_2, hk2 ⟨3, by decide⟩ hu1_3,
              hk2 ⟨4, by decide⟩ hu1_4, hk2 ⟨5, by decide⟩ hu1_5, hk2 ⟨6, by decide⟩ hu1_6,
              hk2 ⟨7, by decide⟩ hu1_7, hk2 ⟨8, by decide⟩ hu1_8, hk2 ⟨9, by decide⟩ hu1_9,
              hk2 ⟨10, by decide⟩ hu1_10, hk2 ⟨13, by decide⟩ hu1_13, hk2 ⟨16, by decide⟩ hu1_16,
              hk2 ⟨17, by decide⟩ hu1_17, hk2 ⟨18, by decide⟩ hu1_18,
              by rw [hk2 ⟨12, by decide⟩ hu1_12]; exact hu12le,
              by rw [hk2 ⟨12, by decide⟩ hu1_12]; simp [hu2_11],
              hu2_G, hu2_rep⟩)
        obtain ⟨u3, hu3_exec, hu3_inv, _⟩ := hinner
        obtain ⟨hu3_1, hu3_2, hu3_3, hu3_4, hu3_5, hu3_6, _, hu3_8, _, hu3_10, hu3_13, hu3_16,
          hu3_17, hu3_18, hu3_12le, hu3_12iff, hu3_G, _⟩ := hu3_inv
        -- 2d. Increment `grp += 1`
        have hfit1 : Fits w 1 := hfit_set.of_le (by clear * -; omega)
        have hgrp_le_n : grp + 1 ≤ n + 1 := by
          have hg1 : 1 ≤ g := (gdGroupSize_spec hq).1
          have h1 : grp ≤ grp * g := Nat.le_mul_of_pos_right grp hg1
          clear * - h1 hvlt; omega
        have hfit_g1 : Fits w (grp + 1) := hfit_set.of_le (by clear * - hgrp_le_n; omega)
        set u4 := u3.set ⟨19, by omega⟩ 1
        set u5 := u4.set ⟨18, by omega⟩ (grp + 1)
        have hu4 : ExecWithin (B := .standard) w (.op (.const ⟨19, by omega⟩ 1)) u3 u4 1 :=
          (Exec.const (B := .standard) hfit1).within
        have hu5 : ExecWithin (B := .standard) w
            (.op (.bin .add ⟨18, by omega⟩ ⟨18, by omega⟩ ⟨19, by omega⟩)) u4 u5 1 := by
          have h18 : u4.regs ⟨18, by omega⟩ = grp := by
            simp [u4, Data.set, Function.update, Fin.ext_iff, hu3_18]
          have h19 : u4.regs ⟨19, by omega⟩ = 1 := by simp [u4, Data.set, Function.update]
          have hfe : Fits w (BinOp.add.eval (u4.regs ⟨18, by omega⟩) (u4.regs ⟨19, by omega⟩)) := by
            simp only [BinOp.eval, h18, h19]; exact hfit_g1
          have hb := (Exec.bin (w := w) (x := u4) (f := .add)
            (d := ⟨18, by omega⟩) (i := ⟨18, by omega⟩) (j := ⟨19, by omega⟩) hfe).within
          simpa only [BinOp.eval, h18, h19, u5] using hb
        have hu5_r : ∀ (i : Fin 54), i.val ≠ 18 → i.val ≠ 19 →
            u5.regs ⟨i.val, by omega⟩ = u3.regs ⟨i.val, by omega⟩ := fun i h18 h19 ↦ by
          simp [u5, u4, Data.set, Function.update, Fin.ext_iff, h18, h19]
        refine ⟨u5, (hu1_exec.seq (hu2_exec.seq (hu3_exec.seq (hu4.seq hu5)))).mono ?_,
          ⟨(hu5_r ⟨1, by decide⟩ (by decide) (by decide)).trans hu3_1,
           (hu5_r ⟨2, by decide⟩ (by decide) (by decide)).trans hu3_2,
           (hu5_r ⟨3, by decide⟩ (by decide) (by decide)).trans hu3_3,
           (hu5_r ⟨4, by decide⟩ (by decide) (by decide)).trans hu3_4,
           (hu5_r ⟨5, by decide⟩ (by decide) (by decide)).trans hu3_5,
           (hu5_r ⟨6, by decide⟩ (by decide) (by decide)).trans hu3_6,
           (hu5_r ⟨8, by decide⟩ (by decide) (by decide)).trans hu3_8,
           (hu5_r ⟨10, by decide⟩ (by decide) (by decide)).trans hu3_10,
           (hu5_r ⟨13, by decide⟩ (by decide) (by decide)).trans hu3_13,
           (hu5_r ⟨16, by decide⟩ (by decide) (by decide)).trans hu3_16,
           (hu5_r ⟨17, by decide⟩ (by decide) (by decide)).trans hu3_17,
           by rw [hu5_r ⟨12, by decide⟩ (by decide) (by decide)]; exact hu3_12le,
           ?_, hu3_G⟩,
          by simp [u5, Data.set, Function.update]⟩
        · have hvLen_le : vLen ≤ g := min_le_left _ _
          have hmul1 : vLen * (16 * (k + 1) * (n + 1) ^ 3 + 90 * (k + 1) * (n + 1) ^ 2 +
              60 * (k + 1) + 80) ≤
              g * (16 * (k + 1) * (n + 1) ^ 3 + 90 * (k + 1) * (n + 1) ^ 2 +
                60 * (k + 1) + 80) := Nat.mul_le_mul_right _ hvLen_le
          have hmul2 : n ^ (k - 2) * (7 * k * n + 20 * k * k + 60 * k + 96 +
              gdMaxQTime (tQuery := tQuery) k q G + 2) ≤
              n ^ (k - 2) * (7 * k * n + 20 * k * k + 60 * k + 100 +
                gdMaxQTime (tQuery := tQuery) k q G) :=
            Nat.mul_le_mul_left _ (by clear * -; omega)
          rw [hu2_11, Nat.sub_zero]
          have hvl : min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q) = vLen := rfl
          have hnd : G.dim = n := rfl
          rw [hvl, hnd]
          dsimp only [grpTime]; clear * - hmul1 hmul2 hTPrep_le; omega
        · have hne18 : (⟨12, by omega⟩ : Fin (54 + idx.rPrep + idx.rQuery)) ≠ ⟨18, by omega⟩ :=
            Fin.ne_of_val_ne (by simp)
          have hne19 : (⟨12, by omega⟩ : Fin (54 + idx.rPrep + idx.rQuery)) ≠ ⟨19, by omega⟩ :=
            Fin.ne_of_val_ne (by simp)
          simp only [u5, u4, Data.set, Function.update_of_ne hne18, Function.update_of_ne hne19,
            hu3_12iff, hu12iff]
          constructor
          · rintro (⟨grp', hgrp', it', hit', hn', hcl', hocc'⟩ | ⟨it', hit', hn', hcl', hocc'⟩)
            · exact ⟨grp', Nat.lt_succ_of_lt hgrp', it', hit', hn', hcl', hocc'⟩
            · exact ⟨grp, Nat.lt_succ_self grp, it', hit', hn', hcl', hocc'⟩
          · rintro ⟨grp', hgrp', it', hit', hn', hcl', hocc'⟩
            by_cases heq : grp' = grp
            · subst heq; exact Or.inr ⟨it', hit', hn', hcl', hocc'⟩
            · exact Or.inl ⟨grp', Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hgrp') heq,
                it', hit', hn', hcl', hocc'⟩)
      (x := x1)
      (by rw [hx1_18']; exact Nat.zero_le _)
      (by
        have h1 : ∀ (i : Fin 54) {v}, (x1.comap fHost).regs i = v →
            x1.regs ⟨i.val, by omega⟩ = v := fun _ _ h ↦ by simpa [Data.comap, fHost] using h
        exact ⟨h1 ⟨1, by decide⟩ hx1_1, h1 ⟨2, by decide⟩ hx1_2, h1 ⟨3, by decide⟩ hx1_3,
          h1 ⟨4, by decide⟩ hx1_4, h1 ⟨5, by decide⟩ hx1_5, h1 ⟨6, by decide⟩ hx1_6,
          h1 ⟨8, by decide⟩ hx1_8, h1 ⟨10, by decide⟩ hx1_10, h1 ⟨13, by decide⟩ hx1_13,
          h1 ⟨16, by decide⟩ hx1_16, h1 ⟨17, by decide⟩ hx1_17,
          by rw [h1 ⟨12, by decide⟩ hx1_12]; exact Nat.zero_le 1,
          by rw [h1 ⟨12, by decide⟩ hx1_12]; simp [hx1_18'], hx1_G⟩)
    obtain ⟨x2, hx2_exec, hx2_inv, _⟩ := houter
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hx2_12le, hx2_12iff, _⟩ := hx2_inv
    set y := x2.set ⟨0, by omega⟩ (x2.regs ⟨12, by omega⟩)
    have hcopy : ExecWithin (B := .standard) w
        (.op (.copy ⟨0, by omega⟩ ⟨12, by omega⟩)) x2 y 1 :=
      (Exec.copy (B := .standard) (w := w) (x := x2)
        (d := ⟨0, by omega⟩) (s := ⟨12, by omega⟩)).within
    refine ⟨y, (hx1_exec.seq (hx2_exec.seq hcopy)).mono ?_, ?_, ?_⟩
    · simp only [gdCliqueDeciderTime, grpTime, n, g, ng, hx1_18', Nat.sub_zero]
      have hmul : ng * (g * (16 * (k + 1) * (n + 1) ^ 3 + 90 * (k + 1) * (n + 1) ^ 2 +
            60 * (k + 1) + 80) + 54 + gdMaxPrepTime (tPrep := tPrep) k q G +
            n ^ (k - 2) * (7 * k * n + 20 * k * k + 60 * k + 100 +
              gdMaxQTime (tQuery := tQuery) k q G) + 2) ≤
          ng * (g * (16 * (k + 1) * (n + 1) ^ 3 + 90 * (k + 1) * (n + 1) ^ 2 +
            60 * (k + 1) + 80) + 60 + gdMaxPrepTime (tPrep := tPrep) k q G +
            n ^ (k - 2) * (7 * k * n + 20 * k * k + 60 * k + 100 +
              gdMaxQTime (tQuery := tQuery) k q G)) :=
        Nat.mul_le_mul_left _ (by clear * -; omega)
      dsimp only [n, g, ng] at hmul
      clear * - hmul; omega
    · simp [y, Data.set, Function.update, hx2_12le]
    · simp only [y, Data.set, Function.update_self, hx2_12iff]
      constructor
      · rintro ⟨grp, _, it, _, hn, hcl, hocc⟩
        have hred := (gd_neighbor_group_equiv hk G.toSimpleGraph
          (vertexSlice n (grp * g) (min g (n - grp * g)))
          (gdTupleFin n (k - 2) it hn) (gdTupleFin_length n (k - 2) it hn) hcl).mp hocc
        obtain ⟨v, _, u, hKcl⟩ := hred
        exact ⟨insert u (insert v (gdTupleFin n (k - 2) it hn).toFinset), hKcl⟩
      · rintro ⟨K, hKcl⟩
        have hn : 0 < n := by
          by_contra h
          have h0 : n = 0 := by clear * - h; omega
          have hcard := hKcl.card_eq
          have hle : K.card ≤ Fintype.card (Fin n) := Finset.card_le_univ K
          rw [h0, Fintype.card_fin] at hle
          clear * - hcard hle hk; omega
        have hKlen : K.toList.length = k := by rw [Finset.length_toList, hKcl.card_eq]
        match hL : K.toList with
        | [] => rw [hL] at hKlen; simp only [List.length_nil] at hKlen; clear * - hKlen hk; omega
        | [_] =>
          rw [hL] at hKlen; simp only [List.length_singleton] at hKlen; clear * - hKlen hk; omega
        | u :: v :: S =>
          have hSlen : S.length = k - 2 := by
            rw [hL] at hKlen; simp only [List.length_cons] at hKlen; clear * - hKlen hk; omega
          have hnd : (u :: v :: S).Nodup := hL ▸ Finset.nodup_toList K
          have hSnd : S.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
          have hK_eq : insert u (insert v S.toFinset) = K := by
            have h1 : (u :: v :: S).toFinset = K := by ext x; simp [← hL]
            simpa [List.toFinset_cons] using h1
          have hSsub : S.toFinset ⊆ K := fun w hw ↦ by
            rw [← hK_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
          have hScl : G.toSimpleGraph.IsNClique (k - 2) S.toFinset :=
            ⟨hKcl.isClique.subset hSsub, by rw [List.toFinset_card_of_nodup hSnd, hSlen]⟩
          obtain ⟨grp, hgrp, hv_mem⟩ := mem_vertexSlice_of_group (n := n) hq v
          have hocc : (gdGroupText G k (grp * g) (min g (n - grp * g))).toEDString.Occurs
              (gdCliquePattern n S) :=
            (gd_neighbor_group_equiv hk G.toSimpleGraph
              (vertexSlice n (grp * g) (min g (n - grp * g))) S hSlen hScl).mpr
              ⟨v, hv_mem, u, hK_eq.symm ▸ hKcl⟩
          obtain ⟨it, hit, hmap⟩ := tupleOfIter_surj S
          rw [hSlen] at hit hmap
          have hSeq : gdTupleFin n (k - 2) it hn = S := by
            apply List.ext_getElem
            · rw [gdTupleFin_length, hSlen]
            · intro j hj₁ hj₂
              apply Fin.ext
              have hget := congrArg (fun l : List ℕ ↦ l[j]?) hmap
              rw [List.getElem?_eq_getElem
                  (by simp only [tupleOfIter_length]; clear * - hj₁ hj₂ hSlen; omega),
                List.getElem?_eq_getElem
                  (by simp only [List.length_map]; clear * - hj₁ hj₂ hSlen; omega)] at hget
              have hval := Option.some.inj hget
              simpa [gdTupleFin_eq, tupleOfIter_eq] using hval
          exact ⟨grp, hgrp, it, hit, hn, by rwa [hSeq], by rwa [hSeq]⟩

/-- **Theorem 11** (`main.tex:384-401`): Assuming the combinatorial `$k$-Clique` conjecture
(**Conjecture 8**, `KCliqueConjecture C`), no combinatorial (`C`-class) Word-RAM index for
GD-string pattern matching (`GDString.toEDString.Occurs`) preprocesses `T` in polynomial time
`O((T.size + 1)^b)` and answers pattern queries in time
`O((T.length + 1)^d * (P.length + 1)^{1 - ε} + (P.length + 1))` for any constants `b, d` and
`ε > 0`. -/
theorem theorem_gd_indexing_kclique_lower_bound
    (C : WordRAMClass) (hKC : KCliqueConjecture C)
    {ε : ℝ} (hε : 0 < ε) {b d : ℕ} {Cp Cq : ℝ}
    {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    (hInC : idx.InClass C)
    (hClosed : ∀ (k q spaceCoeff spaceExp : ℕ), 3 ≤ k → 1 ≤ q → 1 ≤ spaceCoeff → idx.InClass C →
      C (gdCliqueDeciderCode k q spaceCoeff spaceExp idx.hrPrep idx.hrQuery
        idx.prepCode idx.queryCode))
    (hPrep : ∀ T : GDString ℕ, (tPrep T : ℝ) ≤ Cp * ((T.size : ℝ) + 1) ^ b)
    (hQuery : ∀ (T : GDString ℕ) (P : List ℕ),
      (tQuery T P : ℝ) ≤
        Cq * (((T.length : ℝ) + 1) ^ d * ((P.length : ℝ) + 1) ^ (1 - ε) + ((P.length : ℝ) + 1))) :
    False := by
  set ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have h1ε₀_nn : 0 ≤ 1 - ε₀ := by linarith
  set q : ℕ := max 2 (Nat.ceil ((2 * ((d : ℝ) + 1)) / ε₀))
  have hq2 : 2 ≤ q := le_max_left _ _
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set γ : ℝ := 1 / (q : ℝ)
  have hγ_pos : 0 < γ := one_div_pos.mpr hq_pos
  have hγ_half : γ ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    dsimp only [γ]; rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
  have hγd : γ * (d : ℝ) ≤ ε₀ / 2 := by
    have hq_nat : Nat.ceil ((2 * ((d : ℝ) + 1)) / ε₀) ≤ q := le_max_right _ _
    have hq_ge : (2 * ((d : ℝ) + 1)) / ε₀ ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hq_nat)
    have hmul : 2 * ((d : ℝ) + 1) ≤ (q : ℝ) * ε₀ := (div_le_iff₀ hε₀_pos).mp hq_ge
    have h1 : (d : ℝ) / (q : ℝ) ≤ ε₀ / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    simpa [γ, one_div, mul_comm, div_eq_mul_inv] using h1
  set k : ℕ := max 6 (4 * b + 5)
  have hk3 : 3 ≤ k := by dsimp only [k]; omega
  have hk6 : 6 ≤ k := le_max_left _ _
  have hk4b : 4 * b + 5 ≤ k := le_max_right _ _
  set spaceExp : ℕ := 4 * b
  set spaceCoeff : ℕ := max 1 (Nat.ceil (max Cp 0) * (5 * k) ^ b)
  have hsc1 : 1 ≤ spaceCoeff := le_max_left _ _
  -- Polynomial preprocessing bound for any vertex-slice GD group text
  have hPrepBound : ∀ (G : GraphInput) (vStart vLen : ℕ), vStart + vLen ≤ G.dim →
      (tPrep (gdGroupText G k vStart vLen) : ℝ) ≤
        (spaceCoeff : ℝ) * ((G.dim : ℝ) + 1) ^ (4 * b) := by
    intro G vStart vLen hslice
    set T := gdGroupText G k vStart vLen
    have hSz_nat : T.size + 1 ≤ 5 * k * (G.dim + 1) ^ 4 := by
      have h1 : T.size ≤ vLen * (4 * k * (G.dim + 1) ^ 3) :=
        gdGroupText_size_le G (vStart := vStart) (vLen := vLen) hk3
      have hv_le : vLen ≤ G.dim + 1 := by omega
      have h2 : vLen * (4 * k * (G.dim + 1) ^ 3) ≤ (G.dim + 1) * (4 * k * (G.dim + 1) ^ 3) :=
        Nat.mul_le_mul_right _ hv_le
      have h3 : (G.dim + 1) * (4 * k * (G.dim + 1) ^ 3) + 1 ≤ 5 * k * (G.dim + 1) ^ 4 := by
        have hp : 1 ≤ (G.dim + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        have hmul : (G.dim + 1) * (4 * k * (G.dim + 1) ^ 3) = 4 * k * (G.dim + 1) ^ 4 := by ring
        nlinarith only [hk3, hp, hmul]
      omega
    have hSz : (T.size : ℝ) + 1 ≤ (5 * k : ℝ) * ((G.dim : ℝ) + 1) ^ 4 := by exact_mod_cast hSz_nat
    have hCp : Cp ≤ (Nat.ceil (max Cp 0) : ℝ) :=
      (le_max_left Cp 0).trans (Nat.le_ceil (max Cp 0))
    have hsc_ge : (Nat.ceil (max Cp 0) : ℝ) * (5 * k : ℝ) ^ b ≤ (spaceCoeff : ℝ) := by
      have hnat : Nat.ceil (max Cp 0) * (5 * k) ^ b ≤ spaceCoeff := le_max_right _ _
      exact_mod_cast hnat
    have hpow : ((T.size : ℝ) + 1) ^ b ≤ (5 * k : ℝ) ^ b * ((G.dim : ℝ) + 1) ^ (4 * b) := by
      calc ((T.size : ℝ) + 1) ^ b
          ≤ ((5 * k : ℝ) * ((G.dim : ℝ) + 1) ^ 4) ^ b := pow_le_pow_left₀ (by positivity) hSz b
        _ = (5 * k : ℝ) ^ b * (((G.dim : ℝ) + 1) ^ 4) ^ b := mul_pow _ _ _
        _ = (5 * k : ℝ) ^ b * ((G.dim : ℝ) + 1) ^ (4 * b) := by rw [← pow_mul]
    calc (tPrep T : ℝ)
        ≤ Cp * ((T.size : ℝ) + 1) ^ b := hPrep T
      _ ≤ (Nat.ceil (max Cp 0) : ℝ) * ((T.size : ℝ) + 1) ^ b :=
          mul_le_mul_of_nonneg_right hCp (by positivity)
      _ ≤ (Nat.ceil (max Cp 0) : ℝ) * ((5 * k : ℝ) ^ b * ((G.dim : ℝ) + 1) ^ (4 * b)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((Nat.ceil (max Cp 0) : ℝ) * (5 * k : ℝ) ^ b) * ((G.dim : ℝ) + 1) ^ (4 * b) := by ring
      _ ≤ (spaceCoeff : ℝ) * ((G.dim : ℝ) + 1) ^ (4 * b) :=
          mul_le_mul_of_nonneg_right hsc_ge (by positivity)
  have hSpace : ∀ (G : GraphInput) (vStart vLen : ℕ), vStart + vLen ≤ G.dim →
      idx.idxSpace (gdGroupText G k vStart vLen) ≤ spaceCoeff * (G.dim + 1) ^ spaceExp := by
    intro G vStart vLen hslice
    have h1 : (idx.idxSpace (gdGroupText G k vStart vLen) : ℝ) ≤
        (tPrep (gdGroupText G k vStart vLen) : ℝ) := by
      exact_mod_cast idx.idxSpace_le (gdGroupText G k vStart vLen)
    have h2 : (idx.idxSpace (gdGroupText G k vStart vLen) : ℝ) ≤
        ((spaceCoeff * (G.dim + 1) ^ spaceExp : ℕ) : ℝ) := by
      push_cast [spaceExp]
      exact h1.trans (hPrepBound G vStart vLen hslice)
    exact_mod_cast h2
  set CqPos : ℝ := max Cq 0
  set Kq : ℝ := CqPos * (((k : ℝ) + 2) ^ d * (4 * (k : ℝ)) + 4 * (k : ℝ))
  set K : ℝ := (4 * spaceExp + 4 * k + (q * 4 + 16) + 90 +
    5 * (16 * (k + 1) + 90 * (k + 1) + 60 * (k + 1) + 80 + 60 + spaceCoeff +
      7 * k + 20 * k * k + 60 * k + 100) : ℝ) + 5 * Kq + 1
  have hK_pos : 0 < K := by positivity
  let dec := gdCliqueDeciderOfIndex idx hk3 hq1 hsc1 hSpace
  refine hKC k hk3 γ hγ_pos K hK_pos
    (gdCliqueDeciderTime k q spaceExp (tPrep := tPrep) (tQuery := tQuery))
    dec (hClosed k q spaceCoeff spaceExp hk3 hq1 hsc1 hInC) ?_
  intro G
  set nR : ℝ := (G.dim : ℝ) + 1
  have hn1 : 1 ≤ nR := by dsimp only [nR]; linarith [(Nat.cast_nonneg G.dim : (0 : ℝ) ≤ _)]
  have hn_pos : 0 < nR := by linarith
  have hpow_le : ∀ m : ℕ, (m : ℝ) ≤ (k : ℝ) - γ → nR ^ m ≤ nR ^ ((k : ℝ) - γ) := fun m hm ↦ by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hm
  have h1_le : (1 : ℝ) ≤ nR ^ ((k : ℝ) - γ) := Real.one_le_rpow hn1 (by
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    linarith)
  have h_n1_le : nR ≤ nR ^ ((k : ℝ) - γ) := by
    simpa [pow_one] using hpow_le 1 (by
      have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      norm_num; linarith)
  have h5_le : nR ^ 5 ≤ nR ^ ((k : ℝ) - γ) := hpow_le 5 (by
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    norm_num; linarith)
  have h4b1_le : nR ^ (4 * b + 1) ≤ nR ^ ((k : ℝ) - γ) := hpow_le (4 * b + 1) (by
    have : ((4 * b + 1 : ℕ) : ℝ) + 4 ≤ (k : ℝ) := by
      have : 4 * b + 1 + 4 ≤ k := by omega
      exact_mod_cast this
    linarith)
  -- Analytic bounds on `g = gdGroupSize G.dim q` and `ng = gdGroupCount G.dim q`
  obtain ⟨hg1, hgle, hgpow, hglt⟩ := gdGroupSize_spec (n := G.dim) hq1
  have hg_pos : (0 : ℝ) < (gdGroupSize G.dim q : ℝ) := by
    exact_mod_cast (by omega : 0 < gdGroupSize G.dim q)
  have hg_rpow : (gdGroupSize G.dim q : ℝ) ≤ nR ^ γ := by
    have hpowR : ((gdGroupSize G.dim q : ℝ)) ^ (q : ℝ) ≤ nR := by
      have h1 : (gdGroupSize G.dim q) ^ q ≤ G.dim + 1 := by
        have := le_max_left 1 G.dim; have := le_max_right 1 G.dim; omega
      have h2 : ((gdGroupSize G.dim q : ℝ)) ^ q ≤ nR := by dsimp only [nR]; exact_mod_cast h1
      rwa [Real.rpow_natCast]
    have h3 := Real.rpow_le_rpow (by positivity) hpowR (le_of_lt hγ_pos)
    rw [← Real.rpow_mul (le_of_lt hg_pos), show (q : ℝ) * γ = 1 by dsimp only [γ]; field_simp,
      Real.rpow_one] at h3
    exact h3
  have hng_rpow : (gdGroupCount G.dim q : ℝ) ≤ 5 * nR ^ (1 - γ) := by
    by_cases hn0 : G.dim = 0
    · rw [hn0, gdGroupCount_zero, Nat.cast_zero]; positivity
    · have hpos : 1 ≤ G.dim := by omega
      have h4g : nR ≤ (4 * (gdGroupSize G.dim q : ℝ)) ^ (q : ℝ) := by
        have hnat : G.dim + 1 ≤ (4 * gdGroupSize G.dim q) ^ q := by
          have h1 : gdGroupSize G.dim q + 1 ≤ 2 * gdGroupSize G.dim q := by omega
          have h2 : (gdGroupSize G.dim q + 1) ^ q ≤ (2 * gdGroupSize G.dim q) ^ q :=
            Nat.pow_le_pow_left h1 q
          have h3 : 2 * (2 * gdGroupSize G.dim q) ^ q ≤ (4 * gdGroupSize G.dim q) ^ q := by
            have h4 : (4 * gdGroupSize G.dim q) ^ q = 2 ^ q * (2 * gdGroupSize G.dim q) ^ q := by
              rw [← mul_pow]; congr 1; ring
            have h2q : 2 ≤ 2 ^ q := by
              simpa [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) hq1
            rw [h4]; exact Nat.mul_le_mul_right _ h2q
          omega
        dsimp only [nR]; rw [Real.rpow_natCast]; exact_mod_cast hnat
      have hroot := Real.rpow_le_rpow (by positivity) h4g (le_of_lt hγ_pos)
      rw [← Real.rpow_mul (by positivity), show (q : ℝ) * γ = 1 by dsimp only [γ]; field_simp,
        Real.rpow_one] at hroot
      have hng_le : (gdGroupCount G.dim q : ℝ) ≤ (G.dim : ℝ) / (gdGroupSize G.dim q : ℝ) + 1 := by
        have hmul : gdGroupCount G.dim q * gdGroupSize G.dim q ≤
            G.dim + gdGroupSize G.dim q - 1 := by
          rw [gdGroupCount_eq]
          exact Nat.div_mul_le_self (G.dim + gdGroupSize G.dim q - 1) (gdGroupSize G.dim q)
        have hmulR : (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) ≤
            (G.dim : ℝ) + (gdGroupSize G.dim q : ℝ) := by
          have : gdGroupCount G.dim q * gdGroupSize G.dim q ≤ G.dim + gdGroupSize G.dim q := by
            omega
          exact_mod_cast this
        rw [← sub_le_iff_le_add, le_div_iff₀ hg_pos]; linarith
      have hdiv : (G.dim : ℝ) / (gdGroupSize G.dim q : ℝ) ≤ 4 * nR ^ (1 - γ) := by
        rw [div_le_iff₀ hg_pos]
        have h1 : nR = nR ^ (1 - γ) * nR ^ γ := by
          rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
        have h2 : nR ^ (1 - γ) * nR ^ γ ≤ nR ^ (1 - γ) * (4 * (gdGroupSize G.dim q : ℝ)) :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
        have h3 : (G.dim : ℝ) ≤ nR := by dsimp only [nR]; linarith
        linarith
      have h1_le_ng : (1 : ℝ) ≤ nR ^ (1 - γ) := Real.one_le_rpow hn1 (by linarith)
      linarith
  have hng_le_n : (gdGroupCount G.dim q : ℝ) ≤ nR := by
    have : gdGroupCount G.dim q ≤ G.dim := by
      by_cases hn0 : G.dim = 0
      · rw [hn0, gdGroupCount_zero]
      · rw [gdGroupCount_eq]
        have h1 : 1 ≤ G.dim := by omega
        have hle1 : G.dim + gdGroupSize G.dim q ≤ G.dim * gdGroupSize G.dim q + 1 := by
          nlinarith only [hg1, h1]
        have hle : G.dim + gdGroupSize G.dim q - 1 ≤ G.dim * gdGroupSize G.dim q := by omega
        exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
    dsimp only [nR]; have : (gdGroupCount G.dim q : ℝ) ≤ (G.dim : ℝ) := by exact_mod_cast this
    linarith
  have hg_le_n : (gdGroupSize G.dim q : ℝ) ≤ nR := by
    have : gdGroupSize G.dim q ≤ G.dim + 1 := by
      have := le_max_left 1 G.dim; have := le_max_right 1 G.dim; omega
    dsimp only [nR]; exact_mod_cast this
  -- Bound `gdMaxPrepTime` and `gdMaxQTime`
  have hmaxPrep : (gdMaxPrepTime (tPrep := tPrep) k q G : ℝ) ≤ (spaceCoeff : ℝ) * nR ^ (4 * b) := by
    have hfold : ∀ ls : List (GDString ℕ),
        (∀ T ∈ ls, (tPrep T : ℝ) ≤ (spaceCoeff : ℝ) * nR ^ (4 * b)) →
        ((ls.foldr (fun T acc ↦ max (tPrep T) acc) 0 : ℕ) : ℝ) ≤
          (spaceCoeff : ℝ) * nR ^ (4 * b) := by
      intro ls hls
      induction ls with
      | nil => simp only [List.foldr_nil, CharP.cast_eq_zero]; positivity
      | cons T rest ih =>
        simp only [List.foldr_cons, Nat.cast_max]
        exact max_le (hls T (by simp)) (ih fun U hU ↦ hls U (List.mem_cons_of_mem _ hU))
    apply hfold
    intro T hT
    simp only [gdAllGroupTexts, List.mem_map, List.mem_range] at hT
    obtain ⟨grp, hgrp, rfl⟩ := hT
    have hvlt := gdGroupCount_start_lt hq1 hgrp
    exact hPrepBound G _ _ (by omega)
  have hmaxQ : (gdMaxQTime (tQuery := tQuery) k q G : ℝ) ≤ Kq * nR := by
    have hfold1 : ∀ ls : List (GDString ℕ),
        (∀ T ∈ ls, ∀ P ∈ gdAllPats G.dim (k - 2), (tQuery T P : ℝ) ≤ Kq * nR) →
        ((ls.foldr (fun T acc ↦ max ((gdAllPats G.dim (k - 2)).foldr
          (fun P acc' ↦ max (tQuery T P) acc') 0) acc) 0 : ℕ) : ℝ) ≤ Kq * nR := by
      intro ls hls
      induction ls with
      | nil => simp only [List.foldr_nil, CharP.cast_eq_zero]; positivity
      | cons T rest ih =>
        simp only [List.foldr_cons, Nat.cast_max]
        refine max_le ?_ (ih fun U hU ↦ hls U (List.mem_cons_of_mem _ hU))
        have hfold2 : ∀ ps : List (List ℕ), (∀ P ∈ ps, (tQuery T P : ℝ) ≤ Kq * nR) →
            ((ps.foldr (fun P acc' ↦ max (tQuery T P) acc') 0 : ℕ) : ℝ) ≤ Kq * nR := by
          intro ps hps
          induction ps with
          | nil => simp only [List.foldr_nil, CharP.cast_eq_zero]; positivity
          | cons P prest ihp =>
            simp only [List.foldr_cons, Nat.cast_max]
            exact max_le (hps P (by simp)) (ihp fun Q hQ ↦ hps Q (List.mem_cons_of_mem _ hQ))
        exact hfold2 _ (hls T (by simp))
    apply hfold1
    intro T hT P hP
    simp only [gdAllGroupTexts, List.mem_map, List.mem_range] at hT
    obtain ⟨grp, _, rfl⟩ := hT
    have hTlen : ((gdGroupText G k (grp * gdGroupSize G.dim q)
        (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q))).length : ℝ) + 1 ≤
        ((k : ℝ) + 2) * nR ^ γ := by
      have h1 := gdGroupText_length_le G (vStart := grp * gdGroupSize G.dim q)
        (vLen := min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q)) hk3
      have h2 : min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q) * (k + 1) ≤
          gdGroupSize G.dim q * (k + 1) := Nat.mul_le_mul_right _ (min_le_left _ _)
      have h3 : ((gdGroupText G k (grp * gdGroupSize G.dim q)
          (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q))).length : ℝ) ≤
          (gdGroupSize G.dim q : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h1.trans h2
      have h4 : (gdGroupSize G.dim q : ℝ) * ((k : ℝ) + 1) ≤ nR ^ γ * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hg_rpow (by positivity)
      have h5 : (1 : ℝ) ≤ nR ^ γ := Real.one_le_rpow hn1 (le_of_lt hγ_pos)
      linarith
    have hPlen : (P.length : ℝ) + 1 ≤ 4 * (k : ℝ) * nR := by
      have hlen_nat : P.length = (k - 1) * G.dim + 3 * (k - 2) := by
        unfold gdAllPats at hP
        by_cases hn0 : 0 < G.dim
        · simp only [hn0, ↓reduceDIte, List.mem_map, List.mem_range] at hP
          obtain ⟨it, _, rfl⟩ := hP
          rw [gdCliquePattern_length, gdTupleFin_length]
          have : k - 2 + 1 = k - 1 := by omega
          rw [this]
        · simp [hn0] at hP
      have hnat : P.length + 1 ≤ 4 * k * (G.dim + 1) := by
        rw [hlen_nat]
        have hk1 : k - 1 ≤ k := by omega
        have hk2 : k - 2 ≤ k := by omega
        nlinarith only [hk3, hk1, hk2, Nat.zero_le G.dim]
      dsimp only [nR]; exact_mod_cast hnat
    have hTpow : (((gdGroupText G k (grp * gdGroupSize G.dim q)
        (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q))).length : ℝ) + 1) ^ d ≤
        ((k : ℝ) + 2) ^ d * nR ^ (γ * (d : ℝ)) := by
      calc _ ≤ (((k : ℝ) + 2) * nR ^ γ) ^ d := pow_le_pow_left₀ (by positivity) hTlen d
        _ = ((k : ℝ) + 2) ^ d * (nR ^ γ) ^ d := mul_pow _ _ _
        _ = ((k : ℝ) + 2) ^ d * nR ^ (γ * (d : ℝ)) := by rw [← Real.rpow_natCast (nR ^ γ),
            ← Real.rpow_mul (by positivity)]
    have hPpow : ((P.length : ℝ) + 1) ^ (1 - ε) ≤ (4 * (k : ℝ)) * nR ^ (1 - ε₀) := by
      have hP1 : (1 : ℝ) ≤ (P.length : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg P.length : (0 : ℝ) ≤ _)]
      have h4k1 : (1 : ℝ) ≤ 4 * (k : ℝ) := by
        have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
        linarith
      calc ((P.length : ℝ) + 1) ^ (1 - ε)
          ≤ ((P.length : ℝ) + 1) ^ (1 - ε₀) :=
            Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
        _ ≤ (4 * (k : ℝ) * nR) ^ (1 - ε₀) :=
            Real.rpow_le_rpow (by positivity) hPlen h1ε₀_nn
        _ = (4 * (k : ℝ)) ^ (1 - ε₀) * nR ^ (1 - ε₀) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (4 * (k : ℝ)) ^ (1 : ℝ) * nR ^ (1 - ε₀) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le h4k1 (by linarith)) (by positivity)
        _ = (4 * (k : ℝ)) * nR ^ (1 - ε₀) := by rw [Real.rpow_one]
    have hprod_le : nR ^ (γ * (d : ℝ)) * nR ^ (1 - ε₀) ≤ nR := by
      rw [← Real.rpow_add hn_pos]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith :
        γ * (d : ℝ) + (1 - ε₀) ≤ 1)
    have hterm_ab : (((gdGroupText G k (grp * gdGroupSize G.dim q)
        (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q))).length : ℝ) + 1) ^ d *
        ((P.length : ℝ) + 1) ^ (1 - ε) + ((P.length : ℝ) + 1) ≤
        (((k : ℝ) + 2) ^ d * (4 * (k : ℝ)) + 4 * (k : ℝ)) * nR := by
      have h1 : (((gdGroupText G k (grp * gdGroupSize G.dim q)
          (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q))).length : ℝ) + 1) ^ d *
          ((P.length : ℝ) + 1) ^ (1 - ε) ≤
          (((k : ℝ) + 2) ^ d * nR ^ (γ * (d : ℝ))) * ((4 * (k : ℝ)) * nR ^ (1 - ε₀)) :=
        mul_le_mul hTpow hPpow (by positivity) (by positivity)
      have h2 : (((k : ℝ) + 2) ^ d * nR ^ (γ * (d : ℝ))) * ((4 * (k : ℝ)) * nR ^ (1 - ε₀)) =
          ((k : ℝ) + 2) ^ d * (4 * (k : ℝ)) * (nR ^ (γ * (d : ℝ)) * nR ^ (1 - ε₀)) := by ring
      have h3 : ((k : ℝ) + 2) ^ d * (4 * (k : ℝ)) * (nR ^ (γ * (d : ℝ)) * nR ^ (1 - ε₀)) ≤
          ((k : ℝ) + 2) ^ d * (4 * (k : ℝ)) * nR :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      linarith
    have hCq : Cq ≤ CqPos := le_max_left _ _
    calc (tQuery _ P : ℝ)
        ≤ Cq * ((((gdGroupText G k (grp * gdGroupSize G.dim q)
            (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q))).length : ℝ) + 1) ^ d *
            ((P.length : ℝ) + 1) ^ (1 - ε) + ((P.length : ℝ) + 1)) := hQuery _ P
      _ ≤ CqPos * ((((gdGroupText G k (grp * gdGroupSize G.dim q)
            (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q))).length : ℝ) + 1) ^ d *
            ((P.length : ℝ) + 1) ^ (1 - ε) + ((P.length : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hCq (by positivity)
      _ ≤ CqPos * ((((k : ℝ) + 2) ^ d * (4 * (k : ℝ)) + 4 * (k : ℝ)) * nR) :=
          mul_le_mul_of_nonneg_left hterm_ab (by positivity)
      _ = Kq * nR := by dsimp only [Kq]; ring
  -- Combine all terms of `gdCliqueDeciderTime`
  have hng_g_n3 : (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) * nR ^ 3 ≤
      5 * nR ^ ((k : ℝ) - γ) := by
    have h1 : (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) ≤ nR * nR :=
      mul_le_mul hng_le_n hg_le_n (by positivity) (by positivity)
    have h2 : nR * nR * nR ^ 3 = nR ^ 5 := by ring
    have h3 : (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) * nR ^ 3 ≤ nR ^ 5 := by
      rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [h3, h5_le]
  have hng_g_n2 : (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) * nR ^ 2 ≤
      5 * nR ^ ((k : ℝ) - γ) := by
    have h1 : nR ^ 2 ≤ nR ^ 3 := pow_le_pow_right₀ hn1 (by omega)
    have h2 : (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) * nR ^ 2 ≤
        (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) * nR ^ 3 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans hng_g_n3
  have hng_g : (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) ≤
      5 * nR ^ ((k : ℝ) - γ) := by
    have h1 : (1 : ℝ) ≤ nR ^ 3 := one_le_pow₀ hn1
    have h2 : (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) ≤
        (gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) * nR ^ 3 :=
      le_mul_of_one_le_right (by positivity) h1
    exact h2.trans hng_g_n3
  have hng_prep : (gdGroupCount G.dim q : ℝ) * (gdMaxPrepTime (tPrep := tPrep) k q G : ℝ) ≤
      5 * (spaceCoeff : ℝ) * nR ^ ((k : ℝ) - γ) := by
    have h1 : (gdGroupCount G.dim q : ℝ) * (gdMaxPrepTime (tPrep := tPrep) k q G : ℝ) ≤
        nR * ((spaceCoeff : ℝ) * nR ^ (4 * b)) :=
      mul_le_mul hng_le_n hmaxPrep (by positivity) (by positivity)
    have h2 : nR * ((spaceCoeff : ℝ) * nR ^ (4 * b)) = (spaceCoeff : ℝ) * nR ^ (4 * b + 1) := by
      rw [pow_succ]; ring
    have h3 : (spaceCoeff : ℝ) * nR ^ (4 * b + 1) ≤ (spaceCoeff : ℝ) * nR ^ ((k : ℝ) - γ) :=
      mul_le_mul_of_nonneg_left h4b1_le (by positivity)
    have h4 : (0 : ℝ) ≤ (spaceCoeff : ℝ) * nR ^ ((k : ℝ) - γ) := by positivity
    linarith
  have hng_nk2_n : (gdGroupCount G.dim q : ℝ) * ((G.dim : ℝ) ^ (k - 2) * nR) ≤
      5 * nR ^ ((k : ℝ) - γ) := by
    have hnk2 : (G.dim : ℝ) ^ (k - 2) ≤ nR ^ (k - 2) :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [nR]; linarith) _
    have h1 : (gdGroupCount G.dim q : ℝ) * ((G.dim : ℝ) ^ (k - 2) * nR) ≤
        (5 * nR ^ (1 - γ)) * (nR ^ (k - 2) * nR) :=
      mul_le_mul hng_rpow (mul_le_mul_of_nonneg_right hnk2 (by positivity))
        (by positivity) (by positivity)
    have h2 : nR ^ (1 - γ) * (nR ^ (k - 2) * nR) = nR ^ ((k : ℝ) - γ) := by
      have hk1 : k - 2 + 1 = k - 1 := by omega
      have h_eq : nR ^ (k - 2) * nR = nR ^ (k - 1) := by rw [← pow_succ, hk1]
      rw [h_eq, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]
      congr 1
      have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
      linarith
    calc _ ≤ (5 * nR ^ (1 - γ)) * (nR ^ (k - 2) * nR) := h1
      _ = 5 * (nR ^ (1 - γ) * (nR ^ (k - 2) * nR)) := by ring
      _ = 5 * nR ^ ((k : ℝ) - γ) := by rw [h2]
  have hng_nk2_dim : (gdGroupCount G.dim q : ℝ) * ((G.dim : ℝ) ^ (k - 2) * (G.dim : ℝ)) ≤
      5 * nR ^ ((k : ℝ) - γ) := by
    have h1 : (G.dim : ℝ) ^ (k - 2) * (G.dim : ℝ) ≤ (G.dim : ℝ) ^ (k - 2) * nR :=
      mul_le_mul_of_nonneg_left (by dsimp only [nR]; linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hng_nk2_n
  have hng_nk2 : (gdGroupCount G.dim q : ℝ) * (G.dim : ℝ) ^ (k - 2) ≤
      5 * nR ^ ((k : ℝ) - γ) := by
    have h1 : (G.dim : ℝ) ^ (k - 2) ≤ (G.dim : ℝ) ^ (k - 2) * nR :=
      le_mul_of_one_le_right (by positivity) hn1
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hng_nk2_n
  have hng_nk2_q : (gdGroupCount G.dim q : ℝ) *
      ((G.dim : ℝ) ^ (k - 2) * (gdMaxQTime (tQuery := tQuery) k q G : ℝ)) ≤
      5 * Kq * nR ^ ((k : ℝ) - γ) := by
    have h1 : (gdGroupCount G.dim q : ℝ) *
        ((G.dim : ℝ) ^ (k - 2) * (gdMaxQTime (tQuery := tQuery) k q G : ℝ)) ≤
        (gdGroupCount G.dim q : ℝ) * ((G.dim : ℝ) ^ (k - 2) * (Kq * nR)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmaxQ (by positivity)) (by positivity)
    have h2 : (gdGroupCount G.dim q : ℝ) * ((G.dim : ℝ) ^ (k - 2) * (Kq * nR)) =
        Kq * ((gdGroupCount G.dim q : ℝ) * ((G.dim : ℝ) ^ (k - 2) * nR)) := by ring
    have h3 : Kq * ((gdGroupCount G.dim q : ℝ) * ((G.dim : ℝ) ^ (k - 2) * nR)) ≤
        Kq * (5 * nR ^ ((k : ℝ) - γ)) := mul_le_mul_of_nonneg_left hng_nk2_n (by positivity)
    linarith
  have hng_c60 : (gdGroupCount G.dim q : ℝ) ≤ 5 * nR ^ ((k : ℝ) - γ) := by
    have h1 : (gdGroupCount G.dim q : ℝ) ≤ nR ^ ((k : ℝ) - γ) := hng_le_n.trans h_n1_le
    have h_nn : (0 : ℝ) ≤ nR ^ ((k : ℝ) - γ) := by positivity
    linarith
  simp only [gdCliqueDeciderTime]
  push_cast
  have h_nn : (0 : ℝ) ≤ nR ^ ((k : ℝ) - γ) := by positivity
  have hgoal_expand : K * nR ^ ((k : ℝ) - γ) =
      (4 * (spaceExp : ℝ) + 4 * (k : ℝ) + 90) * nR ^ ((k : ℝ) - γ) +
      ((q : ℝ) * 4 + 16) * nR ^ ((k : ℝ) - γ) +
      (16 * ((k : ℝ) + 1)) * (5 * nR ^ ((k : ℝ) - γ)) +
      (90 * ((k : ℝ) + 1)) * (5 * nR ^ ((k : ℝ) - γ)) +
      (60 * ((k : ℝ) + 1) + 80) * (5 * nR ^ ((k : ℝ) - γ)) +
      60 * (5 * nR ^ ((k : ℝ) - γ)) +
      5 * (spaceCoeff : ℝ) * nR ^ ((k : ℝ) - γ) +
      (7 * (k : ℝ)) * (5 * nR ^ ((k : ℝ) - γ)) +
      (20 * (k : ℝ) * (k : ℝ) + 60 * (k : ℝ) + 100) * (5 * nR ^ ((k : ℝ) - γ)) +
      5 * Kq * nR ^ ((k : ℝ) - γ) + nR ^ ((k : ℝ) - γ) := by
    dsimp only [K]; ring
  have ht1 : 4 * (spaceExp : ℝ) + 4 * (k : ℝ) + 90 ≤
      (4 * (spaceExp : ℝ) + 4 * (k : ℝ) + 90) * nR ^ ((k : ℝ) - γ) :=
    le_mul_of_one_le_right (by positivity) h1_le
  have ht2 : nR * ((q : ℝ) * 4 + 16) ≤ ((q : ℝ) * 4 + 16) * nR ^ ((k : ℝ) - γ) := by
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left h_n1_le (by positivity : (0 : ℝ) ≤ (q : ℝ) * 4 + 16)
  have ht3 : (16 * ((k : ℝ) + 1)) *
      ((gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) * nR ^ 3) ≤
      (16 * ((k : ℝ) + 1)) * (5 * nR ^ ((k : ℝ) - γ)) :=
    mul_le_mul_of_nonneg_left hng_g_n3 (by positivity)
  have ht4 : (90 * ((k : ℝ) + 1)) *
      ((gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ) * nR ^ 2) ≤
      (90 * ((k : ℝ) + 1)) * (5 * nR ^ ((k : ℝ) - γ)) :=
    mul_le_mul_of_nonneg_left hng_g_n2 (by positivity)
  have ht5 : (60 * ((k : ℝ) + 1) + 80) * ((gdGroupCount G.dim q : ℝ) * (gdGroupSize G.dim q : ℝ)) ≤
      (60 * ((k : ℝ) + 1) + 80) * (5 * nR ^ ((k : ℝ) - γ)) :=
    mul_le_mul_of_nonneg_left hng_g (by positivity)
  have ht6 : (60 : ℝ) * (gdGroupCount G.dim q : ℝ) ≤ 60 * (5 * nR ^ ((k : ℝ) - γ)) :=
    mul_le_mul_of_nonneg_left hng_c60 (by norm_num)
  have ht7 : (7 * (k : ℝ)) * ((gdGroupCount G.dim q : ℝ) * ((G.dim : ℝ) ^ (k - 2) * (G.dim : ℝ))) ≤
      (7 * (k : ℝ)) * (5 * nR ^ ((k : ℝ) - γ)) :=
    mul_le_mul_of_nonneg_left hng_nk2_dim (by positivity)
  have ht8 : (20 * (k : ℝ) * (k : ℝ) + 60 * (k : ℝ) + 100) *
      ((gdGroupCount G.dim q : ℝ) * (G.dim : ℝ) ^ (k - 2)) ≤
      (20 * (k : ℝ) * (k : ℝ) + 60 * (k : ℝ) + 100) * (5 * nR ^ ((k : ℝ) - γ)) :=
    mul_le_mul_of_nonneg_left hng_nk2 (by positivity)
  rw [show ((G.dim : ℝ) + 1) ^ ((k : ℝ) - γ) = nR ^ ((k : ℝ) - γ) from rfl, hgoal_expand]
  dsimp only [nR] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 hng_prep hng_nk2_q h_nn ⊢
  nlinarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, hng_prep, hng_nk2_q, h_nn]

/-- Bare-exponent form of **Theorem 11** (`main.tex:384-401`): under `KCliqueConjecture C`, no
combinatorial (`C`-class) Word-RAM index for GD-string matching preprocesses `T` in `O(N^b)` time
and answers queries in `O(n^d * m^{1 - ε} + m)` time for constants `b, d` and `ε > 0`. -/
theorem theorem_gd_indexing_kclique_lower_bound_bare
    (C : WordRAMClass) (hKC : KCliqueConjecture C)
    {ε : ℝ} (hε : 0 < ε) {b d : ℕ} {Cp Cq : ℝ} (hCp : 0 ≤ Cp) (hCq : 0 ≤ Cq)
    {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    (hInC : idx.InClass C)
    (hClosed : ∀ (k q spaceCoeff spaceExp : ℕ), 3 ≤ k → 1 ≤ q → 1 ≤ spaceCoeff → idx.InClass C →
      C (gdCliqueDeciderCode k q spaceCoeff spaceExp idx.hrPrep idx.hrQuery
        idx.prepCode idx.queryCode))
    (hPrep : ∀ T : GDString ℕ, (tPrep T : ℝ) ≤ Cp * (T.size : ℝ) ^ b)
    (hQuery : ∀ (T : GDString ℕ) (P : List ℕ),
      (tQuery T P : ℝ) ≤
        Cq * ((T.length : ℝ) ^ d * (P.length : ℝ) ^ (1 - ε) + (P.length : ℝ))) :
    False := by
  refine theorem_gd_indexing_kclique_lower_bound C hKC (ε := min ε (1 / 2))
    (lt_min hε (by norm_num)) (b := b) (d := d) (Cp := Cp) (Cq := Cq) idx hInC hClosed
    (fun T ↦ ?_) (fun T P ↦ ?_)
  · refine (hPrep T).trans (mul_le_mul_of_nonneg_left ?_ hCp)
    exact pow_le_pow_left₀ (by positivity) (by linarith) b
  · have hnn : 0 ≤ 1 - min ε (1 / 2) := by
      have : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith
    have hTpow : (T.length : ℝ) ^ d ≤ ((T.length : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have hPpow : (P.length : ℝ) ^ (1 - ε) ≤ ((P.length : ℝ) + 1) ^ (1 - min ε (1 / 2)) := by
      rcases Nat.eq_zero_or_pos P.length with h0 | hpos
      · rw [h0, Nat.cast_zero]
        by_cases he : 1 - ε = 0
        · rw [he, Real.rpow_zero]; exact Real.one_le_rpow (by norm_num) hnn
        · rw [Real.zero_rpow he]; exact Real.rpow_nonneg (by norm_num) _
      · have h1 : (1 : ℝ) ≤ P.length := by exact_mod_cast hpos
        calc (P.length : ℝ) ^ (1 - ε)
            ≤ (P.length : ℝ) ^ (1 - min ε (1 / 2)) :=
              Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left ε (1 / 2)])
          _ ≤ ((P.length : ℝ) + 1) ^ (1 - min ε (1 / 2)) :=
              Real.rpow_le_rpow (by positivity) (by linarith) hnn
    refine (hQuery T P).trans (mul_le_mul_of_nonneg_left ?_ hCq)
    have hmul : (T.length : ℝ) ^ d * (P.length : ℝ) ^ (1 - ε) ≤
        ((T.length : ℝ) + 1) ^ d * ((P.length : ℝ) + 1) ^ (1 - min ε (1 / 2)) :=
      mul_le_mul hTpow hPpow (by positivity) (by positivity)
    linarith

end Papers.arxiv_2607_08566
