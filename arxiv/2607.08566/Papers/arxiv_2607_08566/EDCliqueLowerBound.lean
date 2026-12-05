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

public import Papers.arxiv_2607_08566.EDCliqueHost
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Theorem 14 (ED-String Indexing Lower Bound under `$k$-Clique`)

This module proves **Theorem 14** (`main.tex:441-450`) of Estéban Gabory, *Algorithms and Indexing
Lower Bounds for Variable String Matching* (`arXiv:2607.08566`):

* `edCliqueDeciderCode` / `edCliqueDeciderOfIndex`: unconditionally constructs a uniform
  `WordRAMDecider (HasKClique k) GraphInput.enc` from any `WordRAMOnlineIndex` for ED-string
  pattern matching (`EDString.Occurs`) with polynomial preprocessing, using `writeEDCliqueTextCode`,
  `unpackTupleCode`, `checkTupleCliqueCode`, `writeEDPatCode`, and `lemma_ed_reduction`
  (**Lemma 12**).
* **Theorem 14** (`theorem_ed_indexing_kclique_lower_bound`, `main.tex:441-450`): assuming
  `KCliqueConjecture C` (**Conjecture 8**), no combinatorial (`C`-class) Word-RAM index for
  ED-string matching preprocesses `T` in polynomial time `O((T.size + 1)^b)` and answers queries
  in time `O((T.length + 1)^d * (P.length + 1)^{2 - ε})` for any constants `b, d` and `ε > 0`.

## Main definitions

* `Papers.arxiv_2607_08566.edCliqueDeciderCode`: verified Word-RAM `$k$-clique` reduction
  combining `writeEDCliqueTextCode`, `writeEDPatCode`, and an ED-string index's `prepCode` and
  `queryCode`.
* `Papers.arxiv_2607_08566.edCliqueDeciderOfIndex`: unconditional `WordRAMDecider (HasKClique k)`
  derived from any ED-string `WordRAMOnlineIndex` whose index space obeys a polynomial cap.

## Main results

* `Papers.arxiv_2607_08566.theorem_ed_indexing_kclique_lower_bound`: **Theorem 14**
  (`main.tex:441-450`).
* `Papers.arxiv_2607_08566.theorem_ed_indexing_kclique_lower_bound_bare`: bare-exponent form
  (`O(N^b)` preprocessing and `O(n^d * m^{2 - ε})` query time).

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
* K. Bringmann, M. Künnemann, and A. Abboud, *A dichotomy for regular expression membership
  testing*, FOCS 2016.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-! ### 1. List maximum helpers and uniform per-tuple pattern catalog -/

private def listMax (ws : List ℕ) : ℕ :=
  ws.foldr max 0

private theorem le_listMax {ws : List ℕ} {v : ℕ} (hv : v ∈ ws) : v ≤ listMax ws := by
  induction ws with
  | nil => simp at hv
  | cons a rest ih =>
    simp only [listMax, List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

private theorem le_foldr_max {α : Type*} (f : α → ℕ) {ls : List α} {a : α} (ha : a ∈ ls) :
    f a ≤ ls.foldr (fun x acc ↦ max (f x) acc) 0 := by
  induction ls with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

/-- All length-`r` patterns `edCliquePattern n S` enumerated by base-`n` indices `0 .. n^r - 1`. -/
private def edAllPats (n r : ℕ) : List (List ℕ) :=
  if hn : 0 < n then
    (List.range (n ^ r)).map fun it ↦
      edCliquePattern n ((List.finRange r).map fun j ↦
        ⟨(it / n ^ j.val) % n, Nat.mod_lt _ hn⟩)
  else if r = 0 then [edCliquePattern 0 []] else []

private theorem mem_edAllPats {n r it : ℕ} (S : List (Fin n)) (hSlen : S.length = r)
    (hit : it < n ^ r) (hSmap : S.map Fin.val = tupleOfIter n r it) :
    edCliquePattern n S ∈ edAllPats n r := by
  unfold edAllPats
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte, List.mem_map, List.mem_range]
    refine ⟨it, hit, ?_⟩
    congr 1
    apply List.ext_getElem
    · simp [hSlen]
    · intro j hj₁ hj₂
      apply Fin.ext
      have hget := congrArg (fun l : List ℕ ↦ l[j]?) hSmap
      rw [List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by simp [tupleOfIter_length]; omega)] at hget
      have hval := Option.some.inj hget
      simp only [List.getElem_map, List.getElem_finRange, tupleOfIter_eq,
        List.getElem_range] at hval ⊢
      exact hval.symm
  · have hn0 : n = 0 := by omega
    subst hn0
    cases r with
    | zero =>
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, List.mem_singleton]
      have hnil : S = [] := List.eq_nil_of_length_eq_zero hSlen
      rw [hnil]
    | succ r' =>
      rw [zero_pow (Nat.succ_ne_zero r')] at hit
      omega

private theorem edCliquePattern_length_of_len {n r : ℕ} (S : List (Fin n)) (hS : S.length = r) :
    (edCliquePattern n S).length = 2 * ((r + 1) * n + 3 * r) + 5 := by
  rw [edCliquePattern_length, hS]

private theorem edCliqueText_size_bound {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (edCliqueText G k).size + 1 ≤ 4 * k * (n + 1) ^ 3 := by
  have hcor := (corollary_ed_reduction hk G).2.1
  have h1 : 2 * n * (n + 1) + n ^ 2 * (2 * n + 3) + 2 * (k - 2) * n ^ 2 * (n + 3) + 1 + 1 ≤
      4 * k * (n + 1) ^ 3 := by
    have hcube : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    have hk2 : k - 2 + 2 = k := by omega
    have hsub : 2 * (k - 2) * (n ^ 2 * (n + 3)) ≤ 2 * k * (n ^ 2 * (n + 3)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpoly : n ^ 2 * (n + 3) = n ^ 3 + 3 * n ^ 2 := by ring
    have hnn1 : 0 ≤ n := Nat.zero_le n
    have hnn2 : 0 ≤ n ^ 2 := Nat.zero_le (n ^ 2)
    have hnn3 : 0 ≤ n ^ 3 := Nat.zero_le (n ^ 3)
    rw [hcube]
    nlinarith only [hk, hk2, hsub, hpoly, hnn1, hnn2, hnn3]
  omega

/-- Computable finite language of a list of ED segments over `ℕ`. -/
private def edLanguageFinset : List (EDSegment ℕ) → Finset (List ℕ)
  | [] => {[]}
  | seg :: rest => seg.strings.biUnion fun s ↦ (edLanguageFinset rest).image (s ++ ·)

private theorem mem_edLanguageFinset_iff (segs : List (EDSegment ℕ)) (w : List ℕ) :
    w ∈ edLanguageFinset segs ↔ w ∈ (EDString.mk segs).language := by
  induction segs generalizing w with
  | nil => simp [edLanguageFinset, EDString.language_mk_nil]
  | cons seg rest ih =>
    simp only [edLanguageFinset, EDString.language_mk_cons, Finset.mem_biUnion, Finset.mem_image,
      mem_stringProd_iff]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨s, hs, t, (ih t).mp ht, rfl⟩
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨s, hs, t, (ih t).mpr ht, rfl⟩

/-- Computable Boolean specification of ED-string pattern matching (`EDString.Occurs`). -/
def edOccursBool (T : EDString ℕ) (P : List ℕ) : Bool :=
  decide (∃ s ∈ edLanguageFinset T.segments, P <:+: s)

/-- `edOccursBool T P = true` if and only if `P` occurs in the ED string `T`. -/
theorem edOccursBool_eq_true_iff (T : EDString ℕ) (P : List ℕ) :
    edOccursBool T P = true ↔ T.Occurs P := by
  cases T with
  | mk segs =>
    simp [edOccursBool, EDString.occurs_iff_exists_infix, mem_edLanguageFinset_iff]

/-! ### 2. Parametric index wrappers and full `edCliqueDeciderCode` -/

private def edCallPrepCode (rPrep rQuery : ℕ) (hrP : 3 ≤ rPrep)
    (prepCode : Code .standard rPrep) : Code .standard (50 + rPrep + rQuery) :=
  let fPrep : Fin rPrep → Fin (50 + rPrep + rQuery) := fun i ↦ ⟨50 + i.val, by omega⟩
  .seq (.op (.copy (fPrep ⟨0, by omega⟩) ⟨6, by omega⟩))
  (.seq (.op (.copy (fPrep ⟨1, by omega⟩) ⟨14, by omega⟩))
  (.seq (.op (.copy (fPrep ⟨2, by omega⟩) ⟨7, by omega⟩))
        (prepCode.rename fPrep)))

private def edBodyPostCode (rPrep rQuery : ℕ) (hrQ : 5 ≤ rQuery)
    (queryCode : Code .standard rQuery) : Code .standard (50 + rPrep + rQuery) :=
  let fQuery : Fin rQuery → Fin (50 + rPrep + rQuery) := fun i ↦ ⟨50 + rPrep + i.val, by omega⟩
  .seq (.op (.const ⟨16, by omega⟩ 1))
  (.seq (.branch (.eq ⟨14, by omega⟩ ⟨16, by omega⟩)
    (.seq (.op (.copy (fQuery ⟨0, by omega⟩) ⟨7, by omega⟩))
    (.seq (.op (.copy (fQuery ⟨1, by omega⟩) ⟨4, by omega⟩))
    (.seq (.op (.copy (fQuery ⟨2, by omega⟩) ⟨15, by omega⟩))
    (.seq (.op (.copy (fQuery ⟨3, by omega⟩) ⟨5, by omega⟩))
    (.seq (.op (.copy (fQuery ⟨4, by omega⟩) ⟨9, by omega⟩))
    (.seq (queryCode.rename fQuery)
    (.seq (.op (.load ⟨17, by omega⟩ ⟨5, by omega⟩))
    (.seq (.op (.const ⟨16, by omega⟩ 1))
          (.branch (.eq ⟨17, by omega⟩ ⟨16, by omega⟩)
            (.op (.const ⟨12, by omega⟩ 1))
            (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩)))))))))))
    (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩)))
  (.seq (.op (.const ⟨16, by omega⟩ 1))
        (.op (.bin .add ⟨11, by omega⟩ ⟨11, by omega⟩ ⟨16, by omega⟩))))

/-- Verified Word-RAM `$k$-clique` reduction program built from an ED-string index's
preprocessing code `prepCode` and query code `queryCode` (`main.tex:445-450`). -/
def edCliqueDeciderCode (k spaceCoeff spaceExp : ℕ) {rPrep rQuery : ℕ}
    (hrP : 3 ≤ rPrep) (hrQ : 5 ≤ rQuery)
    (prepCode : Code .standard rPrep) (queryCode : Code .standard rQuery) :
    Code .standard (50 + rPrep + rQuery) :=
  let fHost : Fin 50 → Fin (50 + rPrep + rQuery) := fun i ↦ ⟨i.val, by omega⟩
  .seq ((edSetupPrefixCode k spaceCoeff spaceExp).rename fHost)
  (.seq (edCallPrepCode rPrep rQuery hrP prepCode)
  (.seq (.loop (.lt ⟨11, by omega⟩ ⟨10, by omega⟩)
          (.seq (edBodyPreCode.rename fHost)
                (edBodyPostCode rPrep rQuery hrQ queryCode)))
        (.op (.copy ⟨0, by omega⟩ ⟨12, by omega⟩))))

/-! ### 3. Execution proofs for the parametric index wrappers -/

private theorem edCallPrepCode_exec
    {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (EDString ℕ) (List ℕ) Bool
      edOccursBool encEDStringNat encWordNat encBool1 tPrep tQuery)
    (T : EDString ℕ) {w textBase idxBase : ℕ}
    {x : Data (50 + idx.rPrep + idx.rQuery)}
    (hr6 : x.regs ⟨6, by omega⟩ = textBase)
    (hr7 : x.regs ⟨7, by omega⟩ = idxBase)
    (hr14 : x.regs ⟨14, by omega⟩ = (encEDStringNat T).length)
    (hT : MemHolds x.mem textBase (encEDStringNat T))
    (hdisj : MemDisjoint textBase (encEDStringNat T).length idxBase (idx.idxSpace T))
    (hfit : Fits w (max (textBase + (encEDStringNat T).length) (idxBase + idx.idxSpace T) +
      idx.prepWordBound T + 1))
    (hvals : ∀ v ∈ encEDStringNat T, Fits w v) :
    ∃ y, ExecWithin w (edCallPrepCode idx.rPrep idx.rQuery idx.hrPrep idx.prepCode) x y
        (tPrep T + 3) ∧
      (∀ i : Fin 50, y.regs ⟨i.val, by omega⟩ = x.regs ⟨i.val, by omega⟩) ∧
      (T, idxBase, y.mem) ∈ idx.rep ∧
      (∀ a, ¬(idxBase ≤ a ∧ a < idxBase + idx.idxSpace T) → y.mem a = x.mem a) := by
  have hrP := idx.hrPrep
  let fPrep : Fin idx.rPrep → Fin (50 + idx.rPrep + idx.rQuery) := fun i ↦ ⟨50 + i.val, by omega⟩
  have hfPrep_inj : Function.Injective fPrep := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [fPrep] at this; omega)
  set x1 := x.set (fPrep ⟨0, by omega⟩) textBase
  set x2 := x1.set (fPrep ⟨1, by omega⟩) (encEDStringNat T).length
  set x3 := x2.set (fPrep ⟨2, by omega⟩) idxBase
  have he1 : ExecWithin (B := .standard) w
      (.op (.copy (fPrep ⟨0, by omega⟩) ⟨6, by omega⟩)) x x1 1 := by
    have hc := (Exec.copy (B := .standard) (w := w) (x := x)
      (d := fPrep ⟨0, by omega⟩) (s := ⟨6, by omega⟩)).within
    rwa [hr6] at hc
  have he2 : ExecWithin (B := .standard) w
      (.op (.copy (fPrep ⟨1, by omega⟩) ⟨14, by omega⟩)) x1 x2 1 := by
    have hr14' : x1.regs ⟨14, by omega⟩ = (encEDStringNat T).length := by
      simp [x1, fPrep, Data.set, Function.update, Fin.ext_iff, hr14]
    have hc := (Exec.copy (B := .standard) (w := w) (x := x1)
      (d := fPrep ⟨1, by omega⟩) (s := ⟨14, by omega⟩)).within
    rwa [hr14'] at hc
  have he3 : ExecWithin (B := .standard) w
      (.op (.copy (fPrep ⟨2, by omega⟩) ⟨7, by omega⟩)) x2 x3 1 := by
    have hr7' : x2.regs ⟨7, by omega⟩ = idxBase := by
      simp [x2, x1, fPrep, Data.set, Function.update, Fin.ext_iff, hr7]
    have hc := (Exec.copy (B := .standard) (w := w) (x := x2)
      (d := fPrep ⟨2, by omega⟩) (s := ⟨7, by omega⟩)).within
    rwa [hr7'] at hc
  have hx3_mem : x3.mem = x.mem := rfl
  obtain ⟨y, hy_exec, hy_post, hy_fr⟩ :=
    ExecWithin.rename_post hfPrep_inj
      (idx.prep_exec T w textBase idxBase (x3.comap fPrep)
        (by simp [Data.comap, x3, x2, x1, fPrep, Data.set, Function.update, Fin.ext_iff])
        (by simp [Data.comap, x3, x2, fPrep, Data.set, Function.update, Fin.ext_iff])
        (by simp [Data.comap, x3, Data.set, Function.update])
        (by simpa [Data.comap_mem, hx3_mem] using hT) hdisj hfit hvals)
  obtain ⟨hy_rep, hy_mfr⟩ := hy_post
  refine ⟨y, ((he1.seq (he2.seq (he3.seq hy_exec))).mono (by omega)), ?_, ?_, ?_⟩
  · intro i
    have hne : ∀ j : Fin idx.rPrep, fPrep j ≠ ⟨i.val, by omega⟩ := fun j h ↦ by
      have := congrArg Fin.val h; dsimp [fPrep] at this; omega
    rw [hy_fr ⟨i.val, by omega⟩ hne]
    simp [x3, x2, x1, Data.set, Function.update, (hne _).symm]
  · simpa [Data.comap_mem] using hy_rep
  · intro a ha
    simpa [Data.comap_mem, hx3_mem] using hy_mfr a ha

private theorem edBodyPostCode_exec
    {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (EDString ℕ) (List ℕ) Bool
      edOccursBool encEDStringNat encWordNat encBool1 tPrep tQuery)
    (T : EDString ℕ) (P : List ℕ)
    {w patBase outBase idxBase qWorkBase iter found ok : ℕ}
    {x : Data (50 + idx.rPrep + idx.rQuery)}
    (hr4 : x.regs ⟨4, by omega⟩ = patBase)
    (hr5 : x.regs ⟨5, by omega⟩ = outBase)
    (hr7 : x.regs ⟨7, by omega⟩ = idxBase)
    (hr9 : x.regs ⟨9, by omega⟩ = qWorkBase)
    (hr11 : x.regs ⟨11, by omega⟩ = iter)
    (hr12 : x.regs ⟨12, by omega⟩ = found)
    (hr14 : x.regs ⟨14, by omega⟩ = ok)
    (hfound : found ≤ 1)
    (hrep : (T, idxBase, x.mem) ∈ idx.rep)
    (hpat : ok = 1 → x.regs ⟨15, by omega⟩ = (encWordNat P).length ∧
      MemHolds x.mem patBase (encWordNat P))
    (hd1 : MemDisjoint idxBase (idx.idxSpace T) patBase (encWordNat P).length)
    (hd2 : MemDisjoint idxBase (idx.idxSpace T) outBase 1)
    (hd3 : MemDisjoint idxBase (idx.idxSpace T) qWorkBase (idx.workSpace T P))
    (hd4 : MemDisjoint patBase (encWordNat P).length outBase 1)
    (hd5 : MemDisjoint patBase (encWordNat P).length qWorkBase (idx.workSpace T P))
    (hd6 : MemDisjoint outBase 1 qWorkBase (idx.workSpace T P))
    (hfit_q : Fits w (max (max (idxBase + idx.idxSpace T) (patBase + (encWordNat P).length))
      (max (outBase + 1) (qWorkBase + idx.workSpace T P)) + idx.queryWordBound T P + 1))
    (hfit_it : Fits w (iter + 1))
    (hvals : ∀ v ∈ encWordNat P, Fits w v) :
    ∃ y, ExecWithin w (edBodyPostCode idx.rPrep idx.rQuery idx.hrQuery idx.queryCode) x y
        (tQuery T P + 16) ∧
      (∀ i : Fin 50, i.val ≠ 11 → i.val ≠ 12 → i.val ≠ 16 → i.val ≠ 17 →
        y.regs ⟨i.val, by omega⟩ = x.regs ⟨i.val, by omega⟩) ∧
      y.regs ⟨11, by omega⟩ = iter + 1 ∧
      y.regs ⟨12, by omega⟩ ≤ 1 ∧
      (y.regs ⟨12, by omega⟩ = 1 ↔ found = 1 ∨ (ok = 1 ∧ T.Occurs P)) ∧
      (T, idxBase, y.mem) ∈ idx.rep ∧
      (∀ a, ¬(idxBase ≤ a ∧ a < idxBase + idx.idxSpace T) → a ≠ outBase →
        ¬(qWorkBase ≤ a ∧ a < qWorkBase + idx.workSpace T P) → y.mem a = x.mem a) := by
  have hrQ := idx.hrQuery
  have hfit1 : Fits w 1 := hfit_it.of_le (by omega)
  let fQuery : Fin idx.rQuery → Fin (50 + idx.rPrep + idx.rQuery) :=
    fun i ↦ ⟨50 + idx.rPrep + i.val, by omega⟩
  have hfQuery_inj : Function.Injective fQuery := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [fQuery] at this; omega)
  set x1 := x.set ⟨16, by omega⟩ 1
  have he1 : ExecWithin (B := .standard) w (.op (.const ⟨16, by omega⟩ 1)) x x1 1 :=
    (Exec.const (B := .standard) hfit1).within
  have hbranch : ∃ z, ExecWithin w
      (.branch (.eq ⟨14, by omega⟩ ⟨16, by omega⟩)
        (.seq (.op (.copy (fQuery ⟨0, by omega⟩) ⟨7, by omega⟩))
        (.seq (.op (.copy (fQuery ⟨1, by omega⟩) ⟨4, by omega⟩))
        (.seq (.op (.copy (fQuery ⟨2, by omega⟩) ⟨15, by omega⟩))
        (.seq (.op (.copy (fQuery ⟨3, by omega⟩) ⟨5, by omega⟩))
        (.seq (.op (.copy (fQuery ⟨4, by omega⟩) ⟨9, by omega⟩))
        (.seq (idx.queryCode.rename fQuery)
        (.seq (.op (.load ⟨17, by omega⟩ ⟨5, by omega⟩))
        (.seq (.op (.const ⟨16, by omega⟩ 1))
              (.branch (.eq ⟨17, by omega⟩ ⟨16, by omega⟩)
                (.op (.const ⟨12, by omega⟩ 1))
                (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩)))))))))))
        (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩))) x1 z (tQuery T P + 13) ∧
      (∀ i : Fin 50, i.val ≠ 12 → i.val ≠ 16 → i.val ≠ 17 →
        z.regs ⟨i.val, by omega⟩ = x.regs ⟨i.val, by omega⟩) ∧
      z.regs ⟨12, by omega⟩ ≤ 1 ∧
      (z.regs ⟨12, by omega⟩ = 1 ↔ found = 1 ∨ (ok = 1 ∧ T.Occurs P)) ∧
      (T, idxBase, z.mem) ∈ idx.rep ∧
      (∀ a, ¬(idxBase ≤ a ∧ a < idxBase + idx.idxSpace T) → a ≠ outBase →
        ¬(qWorkBase ≤ a ∧ a < qWorkBase + idx.workSpace T P) → z.mem a = x.mem a) := by
    by_cases hok1 : ok = 1
    · obtain ⟨hr15, hP_mem⟩ := hpat hok1
      have hcond : (Cond.eq ⟨14, by omega⟩ ⟨16, by omega⟩).Holds x1 := by
        simp [Cond.Holds, x1, Data.set, Function.update, Fin.ext_iff, hr14, hok1]
      set q1 := x1.set (fQuery ⟨0, by omega⟩) idxBase
      set q2 := q1.set (fQuery ⟨1, by omega⟩) patBase
      set q3 := q2.set (fQuery ⟨2, by omega⟩) (encWordNat P).length
      set q4 := q3.set (fQuery ⟨3, by omega⟩) outBase
      set q5 := q4.set (fQuery ⟨4, by omega⟩) qWorkBase
      have hq1 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨0, by omega⟩) ⟨7, by omega⟩)) x1 q1 1 := by
        have h : x1.regs ⟨7, by omega⟩ = idxBase := by
          simp [x1, Data.set, Function.update, Fin.ext_iff, hr7]
        have hc := (Exec.copy (B := .standard) (w := w) (x := x1)
          (d := fQuery ⟨0, by omega⟩) (s := ⟨7, by omega⟩)).within
        rwa [h] at hc
      have hq2 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨1, by omega⟩) ⟨4, by omega⟩)) q1 q2 1 := by
        have h : q1.regs ⟨4, by omega⟩ = patBase := by
          have hne : fQuery ⟨0, by omega⟩ ≠ ⟨4, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [fQuery] at this; omega
          simp [q1, x1, Data.set, Function.update, hne.symm, Fin.ext_iff, hr4]
        have hc := (Exec.copy (B := .standard) (w := w) (x := q1)
          (d := fQuery ⟨1, by omega⟩) (s := ⟨4, by omega⟩)).within
        rwa [h] at hc
      have hq3 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨2, by omega⟩) ⟨15, by omega⟩)) q2 q3 1 := by
        have h : q2.regs ⟨15, by omega⟩ = (encWordNat P).length := by
          have hne0 : fQuery ⟨0, by omega⟩ ≠ ⟨15, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [fQuery] at this; omega
          have hne1 : fQuery ⟨1, by omega⟩ ≠ ⟨15, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [fQuery] at this; omega
          simp [q2, q1, x1, Data.set, Function.update, hne0.symm, hne1.symm, Fin.ext_iff, hr15]
        have hc := (Exec.copy (B := .standard) (w := w) (x := q2)
          (d := fQuery ⟨2, by omega⟩) (s := ⟨15, by omega⟩)).within
        rwa [h] at hc
      have hq4 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨3, by omega⟩) ⟨5, by omega⟩)) q3 q4 1 := by
        have h : q3.regs ⟨5, by omega⟩ = outBase := by
          have hne : ∀ j : Fin idx.rQuery, fQuery j ≠ ⟨5, by omega⟩ := fun j h ↦ by
            have := congrArg Fin.val h; dsimp [fQuery] at this; omega
          simp [q3, q2, q1, x1, Data.set, Function.update, (hne _).symm, Fin.ext_iff, hr5]
        have hc := (Exec.copy (B := .standard) (w := w) (x := q3)
          (d := fQuery ⟨3, by omega⟩) (s := ⟨5, by omega⟩)).within
        rwa [h] at hc
      have hq5 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨4, by omega⟩) ⟨9, by omega⟩)) q4 q5 1 := by
        have h : q4.regs ⟨9, by omega⟩ = qWorkBase := by
          have hne : ∀ j : Fin idx.rQuery, fQuery j ≠ ⟨9, by omega⟩ := fun j h ↦ by
            have := congrArg Fin.val h; dsimp [fQuery] at this; omega
          simp [q4, q3, q2, q1, x1, Data.set, Function.update, (hne _).symm, Fin.ext_iff, hr9]
        have hc := (Exec.copy (B := .standard) (w := w) (x := q4)
          (d := fQuery ⟨4, by omega⟩) (s := ⟨9, by omega⟩)).within
        rwa [h] at hc
      have hq5_mem : q5.mem = x.mem := rfl
      have henc1 : (encBool1 (edOccursBool T P)).length = 1 := rfl
      obtain ⟨q6, hq6_exec, hq6_post, hq6_fr⟩ :=
        ExecWithin.rename_post hfQuery_inj
          (idx.query_exec T P w idxBase patBase outBase qWorkBase (q5.comap fQuery)
            (by simp [Data.comap, q5, q4, q3, q2, q1, fQuery, Data.set, Function.update,
              Fin.ext_iff])
            (by simp [Data.comap, q5, q4, q3, q2, fQuery, Data.set, Function.update, Fin.ext_iff])
            (by simp [Data.comap, q5, q4, q3, fQuery, Data.set, Function.update, Fin.ext_iff])
            (by simp [Data.comap, q5, q4, fQuery, Data.set, Function.update, Fin.ext_iff])
            (by simp [Data.comap, q5, Data.set, Function.update])
            (by simpa [Data.comap_mem, hq5_mem] using hrep)
            (by simpa [Data.comap_mem, hq5_mem] using hP_mem)
            hd1 (by simpa [henc1] using hd2) hd3 (by simpa [henc1] using hd4) hd5
            (by simpa [henc1] using hd6) (by simpa [henc1] using hfit_q) hvals)
      obtain ⟨hq6_ans, hq6_rep, hq6_mfr⟩ := hq6_post
      have hq6_host : ∀ i : Fin 50, i.val ≠ 16 →
          q6.regs ⟨i.val, by omega⟩ = x.regs ⟨i.val, by omega⟩ := fun i hi ↦ by
        have hne : ∀ j : Fin idx.rQuery, fQuery j ≠ ⟨i.val, by omega⟩ := fun j h ↦ by
          have := congrArg Fin.val h; dsimp [fQuery] at this; omega
        rw [hq6_fr ⟨i.val, by omega⟩ hne]
        simp [q5, q4, q3, q2, q1, x1, Data.set, Function.update, (hne _).symm, Fin.ext_iff, hi]
      have hq6_out : q6.mem outBase = (edOccursBool T P).toNat := by
        have h := hq6_ans 0 (by simp [encBool1_eq])
        simpa [Data.comap_mem, encBool1_eq] using h
      set q7 := q6.set ⟨17, by omega⟩ (edOccursBool T P).toNat
      set q8 := q7.set ⟨16, by omega⟩ 1
      have hq7 : ExecWithin (B := .standard) w
          (.op (.load ⟨17, by omega⟩ ⟨5, by omega⟩)) q6 q7 1 := by
        have h5 : q6.regs ⟨5, by omega⟩ = outBase := by
          rw [hq6_host ⟨5, by decide⟩ (by decide)]; exact hr5
        have hc := (Exec.load (B := .standard) (w := w) (x := q6)
          (d := ⟨17, by omega⟩) (a := ⟨5, by omega⟩)).within
        rwa [h5, hq6_out] at hc
      have hq8 : ExecWithin (B := .standard) w (.op (.const ⟨16, by omega⟩ 1)) q7 q8 1 :=
        (Exec.const (B := .standard) hfit1).within
      have hq6_12 : q6.regs ⟨12, by omega⟩ = found := by
        rw [hq6_host ⟨12, by decide⟩ (by decide)]; exact hr12
      by_cases hocc : T.Occurs P
      · have hb_t : edOccursBool T P = true := (edOccursBool_eq_true_iff T P).mpr hocc
        have hbr2 : ExecWithin (B := .standard) w
            (.branch (.eq ⟨17, by omega⟩ ⟨16, by omega⟩)
              (.op (.const ⟨12, by omega⟩ 1))
              (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩))) q8 (q8.set ⟨12, by omega⟩ 1) 3 := by
          have hc : (Cond.eq ⟨17, by omega⟩ ⟨16, by omega⟩).Holds q8 := by
            simp [Cond.Holds, q8, q7, Data.set, Function.update, Fin.ext_iff, hb_t]
          exact (ExecWithin.branch_pos hc
            (Exec.const (B := .standard) (x := q8) (d := ⟨12, by omega⟩) hfit1).within).mono
            (by omega)
        refine ⟨q8.set ⟨12, by omega⟩ 1,
          (ExecWithin.branch_pos hcond (hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq
            (hq6_exec.seq (hq7.seq (hq8.seq hbr2))))))))).mono (by omega),
          ?_, ?_, ?_, ?_, ?_⟩
        · intro i h12 h16 h17
          simpa [q8, q7, Data.set, Function.update, Fin.ext_iff, h12, h16, h17] using hq6_host i h16
        · simp [Data.set, Function.update]
        · simp [Data.set, Function.update, hok1, hocc]
        · simpa [q8, q7, Data.set_mem, Data.comap_mem] using hq6_rep
        · intro a ha1 ha2 ha3
          have h := hq6_mfr a ha1 (by rw [encBool1_length]; omega) ha3
          simpa [q8, q7, Data.set_mem, Data.comap_mem, hq5_mem] using h
      · have hb_f : edOccursBool T P = false := by
          cases hb : edOccursBool T P
          · rfl
          · exact absurd ((edOccursBool_eq_true_iff T P).mp hb) hocc
        have hbr2 : ExecWithin (B := .standard) w
            (.branch (.eq ⟨17, by omega⟩ ⟨16, by omega⟩)
              (.op (.const ⟨12, by omega⟩ 1))
              (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩))) q8 (q8.set ⟨12, by omega⟩ found) 3 := by
          have hc : ¬(Cond.eq ⟨17, by omega⟩ ⟨16, by omega⟩).Holds q8 := by
            simp [Cond.Holds, q8, q7, Data.set, Function.update, Fin.ext_iff, hb_f]
          have hr12' : q8.regs ⟨12, by omega⟩ = found := by
            simp [q8, q7, Data.set, Function.update, Fin.ext_iff, hq6_12]
          have hcp := (Exec.copy (B := .standard) (w := w) (x := q8)
            (d := ⟨12, by omega⟩) (s := ⟨12, by omega⟩)).within
          rw [hr12'] at hcp
          exact (ExecWithin.branch_neg hc hcp).mono (by omega)
        refine ⟨q8.set ⟨12, by omega⟩ found,
          (ExecWithin.branch_pos hcond (hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq
            (hq6_exec.seq (hq7.seq (hq8.seq hbr2))))))))).mono (by omega),
          ?_, ?_, ?_, ?_, ?_⟩
        · intro i h12 h16 h17
          simpa [q8, q7, Data.set, Function.update, Fin.ext_iff, h12, h16, h17] using hq6_host i h16
        · simp [Data.set, Function.update, hfound]
        · simp [Data.set, Function.update, hocc]
        · simpa [q8, q7, Data.set_mem, Data.comap_mem] using hq6_rep
        · intro a ha1 ha2 ha3
          have h := hq6_mfr a ha1 (by rw [encBool1_length]; omega) ha3
          simpa [q8, q7, Data.set_mem, Data.comap_mem, hq5_mem] using h
    · have hcond : ¬(Cond.eq ⟨14, by omega⟩ ⟨16, by omega⟩).Holds x1 := by
        simp [Cond.Holds, x1, Data.set, Function.update, Fin.ext_iff, hr14, hok1]
      have hr12' : x1.regs ⟨12, by omega⟩ = found := by
        simp [x1, Data.set, Function.update, Fin.ext_iff, hr12]
      have hcp := (Exec.copy (B := .standard) (w := w) (x := x1)
        (d := ⟨12, by omega⟩) (s := ⟨12, by omega⟩)).within
      rw [hr12'] at hcp
      refine ⟨x1.set ⟨12, by omega⟩ found, (ExecWithin.branch_neg hcond hcp).mono (by omega), ?_,
        ?_, ?_, ?_, ?_⟩
      · intro i h12 h16 _
        simp [x1, Data.set, Function.update, Fin.ext_iff, h12, h16]
      · simp [Data.set, Function.update, hfound]
      · simp [Data.set, Function.update, hok1]
      · simpa [x1, Data.set_mem] using hrep
      · intro _ _ _ _; rfl
  obtain ⟨z, hz_exec, hz_host, hz_12le, hz_12iff, hz_rep, hz_mfr⟩ := hbranch
  set z1 := z.set ⟨16, by omega⟩ 1
  set z2 := z1.set ⟨11, by omega⟩ (iter + 1)
  have hz1 : ExecWithin (B := .standard) w (.op (.const ⟨16, by omega⟩ 1)) z z1 1 :=
    (Exec.const (B := .standard) hfit1).within
  have hz2 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨11, by omega⟩ ⟨11, by omega⟩ ⟨16, by omega⟩)) z1 z2 1 := by
    have h11 : z1.regs ⟨11, by omega⟩ = iter := by
      have hne : (⟨11, by omega⟩ : Fin (50 + idx.rPrep + idx.rQuery)) ≠ ⟨16, by omega⟩ :=
        Fin.ne_of_val_ne (by simp)
      simp only [z1, Data.set_regs, Function.update_of_ne hne]
      rw [hz_host ⟨11, by decide⟩ (by decide) (by decide) (by decide), hr11]
    have h16 : z1.regs ⟨16, by omega⟩ = 1 := by simp [z1, Data.set, Function.update]
    have hfit_eval : Fits w (BinOp.add.eval (z1.regs ⟨11, by omega⟩) (z1.regs ⟨16, by omega⟩)) := by
      simp only [BinOp.eval, h11, h16]; exact hfit_it
    have hbin := (Exec.bin (w := w) (x := z1) (f := .add)
      (d := ⟨11, by omega⟩) (i := ⟨11, by omega⟩) (j := ⟨16, by omega⟩) hfit_eval).within
    simpa only [BinOp.eval, h11, h16, z2] using hbin
  refine ⟨z2, (he1.seq (hz_exec.seq (hz1.seq hz2))).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h11 h12 h16 h17
    simpa [z2, z1, Data.set, Function.update, Fin.ext_iff, h11, h16] using hz_host i h12 h16 h17
  · simp [z2, Data.set, Function.update]
  · simp [z2, z1, Data.set, Function.update, Fin.ext_iff, hz_12le]
  · simp [z2, z1, Data.set, Function.update, Fin.ext_iff, hz_12iff]
  · simpa [z2, z1, Data.set_mem] using hz_rep
  · intro a ha1 ha2 ha3
    simpa [z2, z1, Data.set_mem] using hz_mfr a ha1 ha2 ha3

/-! ### 4. Unconditional `edCliqueDeciderOfIndex` and **Theorem 14** -/

/-- Maximum query time of an ED-string index over all `(k - 2)`-tuple clique patterns for `G`. -/
def edMaxQTime {tQuery : EDString ℕ → List ℕ → ℕ} (k : ℕ) (G : GraphInput) : ℕ :=
  (edAllPats G.dim (k - 2)).foldr
    (fun P acc ↦ max (tQuery (edCliqueText G.toSimpleGraph k) P) acc) 0

/-- Maximum query scratch workspace over all `(k - 2)`-tuple clique patterns for `G`. -/
private def edMaxQWorkSpace {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (EDString ℕ) (List ℕ) Bool
      edOccursBool encEDStringNat encWordNat encBool1 tPrep tQuery)
    (k : ℕ) (G : GraphInput) : ℕ :=
  (edAllPats G.dim (k - 2)).foldr
    (fun P acc ↦ max (idx.workSpace (edCliqueText G.toSimpleGraph k) P) acc) 0

/-- Maximum query word-width slack over all `(k - 2)`-tuple clique patterns for `G`. -/
private def edMaxQWordBound {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (EDString ℕ) (List ℕ) Bool
      edOccursBool encEDStringNat encWordNat encBool1 tPrep tQuery)
    (k : ℕ) (G : GraphInput) : ℕ :=
  (edAllPats G.dim (k - 2)).foldr
    (fun P acc ↦ max (idx.queryWordBound (edCliqueText G.toSimpleGraph k) P) acc) 0

/-- Explicit Word-RAM instruction bound of `edCliqueDeciderOfIndex`. -/
def edCliqueDeciderTime (k spaceExp : ℕ)
    {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ} (G : GraphInput) : ℕ :=
  30 * (k + 1) * (G.dim + 1) ^ 3 + 100 * (k + 1) * (G.dim + 1) ^ 2 +
    80 * (k + 1) + 4 * spaceExp + 4 * k + 140 +
    tPrep (edCliqueText G.toSimpleGraph k) +
    G.dim ^ (k - 2) * (14 * k * G.dim + 20 * k * k + 80 * k + 120 +
      edMaxQTime (tQuery := tQuery) k G)

private theorem edCliqueLoopStep_exec
    {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (EDString ℕ) (List ℕ) Bool
      edOccursBool encEDStringNat encWordNat encBool1 tPrep tQuery)
    (G : GraphInput) (T : EDString ℕ) {k w inBase workBase textLen cap maxQT maxQW maxQWB it : ℕ}
    (hk : 3 ≤ k) (hn : 0 < G.dim) (hit : it < G.dim ^ (k - 2))
    {z : Data (50 + idx.rPrep + idx.rQuery)}
    (hz2 : z.regs ⟨2, by omega⟩ = workBase) (hz3 : z.regs ⟨3, by omega⟩ = G.dim)
    (hz4 : z.regs ⟨4, by omega⟩ = workBase + (k - 2))
    (hz5 : z.regs ⟨5, by omega⟩ =
      workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6))
    (hz6 : z.regs ⟨6, by omega⟩ =
      workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1)
    (hz7 : z.regs ⟨7, by omega⟩ =
      workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 + textLen)
    (hz8 : z.regs ⟨8, by omega⟩ = inBase)
    (hz9 : z.regs ⟨9, by omega⟩ =
      workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 + textLen + cap)
    (hz10 : z.regs ⟨10, by omega⟩ = G.dim ^ (k - 2))
    (hz11 : z.regs ⟨11, by omega⟩ = it)
    (hz13 : z.regs ⟨13, by omega⟩ = k - 2)
    (hz12le : z.regs ⟨12, by omega⟩ ≤ 1)
    (hzG : MemHolds z.mem inBase G.enc) (hin : inBase + G.enc.length ≤ workBase)
    (hzRep : (T, workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 + textLen,
      z.mem) ∈ idx.rep)
    (hsp : idx.idxSpace T ≤ cap)
    (hqt_le : tQuery T (edCliquePattern G.dim (edTupleFin G.dim (k - 2) it hn)) ≤ maxQT)
    (hqw_le : idx.workSpace T (edCliquePattern G.dim (edTupleFin G.dim (k - 2) it hn)) ≤ maxQW)
    (hqb_le : idx.queryWordBound T
      (edCliquePattern G.dim (edTupleFin G.dim (k - 2) it hn)) ≤ maxQWB)
    (hfit_pre : Fits w (max it (workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6)) +
      G.dim + k + 10))
    (hfit_qmax : Fits w (workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 +
      textLen + cap + maxQW + maxQWB + 1))
    (hfit_it : Fits w (it + 1))
    (hP_vals : ∀ v ∈ encWordNat (edCliquePattern G.dim (edTupleFin G.dim (k - 2) it hn)),
      Fits w v) :
    ∃ z2, ExecWithin w
        (.seq (edBodyPreCode.rename fun i : Fin 50 ↦ ⟨i.val, by omega⟩)
          (edBodyPostCode idx.rPrep idx.rQuery idx.hrQuery idx.queryCode)) z z2
        (14 * k * G.dim + 20 * k * k + 80 * k + 116 + maxQT) ∧
      z2.regs ⟨2, by omega⟩ = workBase ∧ z2.regs ⟨3, by omega⟩ = G.dim ∧
      z2.regs ⟨4, by omega⟩ = workBase + (k - 2) ∧
      z2.regs ⟨5, by omega⟩ = workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) ∧
      z2.regs ⟨6, by omega⟩ = workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 ∧
      z2.regs ⟨7, by omega⟩ =
        workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 + textLen ∧
      z2.regs ⟨8, by omega⟩ = inBase ∧
      z2.regs ⟨9, by omega⟩ =
        workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 + textLen + cap ∧
      z2.regs ⟨10, by omega⟩ = G.dim ^ (k - 2) ∧ z2.regs ⟨11, by omega⟩ = it + 1 ∧
      z2.regs ⟨13, by omega⟩ = k - 2 ∧ z2.regs ⟨12, by omega⟩ ≤ 1 ∧
      (z2.regs ⟨12, by omega⟩ = 1 ↔ z.regs ⟨12, by omega⟩ = 1 ∨
        (G.toSimpleGraph.IsNClique (k - 2) (edTupleFin G.dim (k - 2) it hn).toFinset ∧
          T.Occurs (edCliquePattern G.dim (edTupleFin G.dim (k - 2) it hn)))) ∧
      MemHolds z2.mem inBase G.enc ∧
      (T, workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 + textLen,
        z2.mem) ∈ idx.rep := by
  let fHost : Fin 50 → Fin (50 + idx.rPrep + idx.rQuery) := fun i ↦ ⟨i.val, by omega⟩
  have hfHost_inj : Function.Injective fHost := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [fHost] at this; omega)
  set patSpace := 2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6
  set patBase := workBase + (k - 2)
  set outBase := patBase + patSpace
  set textBase := outBase + 1
  set idxBase := textBase + textLen
  set qWorkBase := idxBase + cap
  set S := edTupleFin G.dim (k - 2) it hn
  set P := edCliquePattern G.dim S
  have hSlen : S.length = k - 2 := edTupleFin_length G.dim (k - 2) it hn
  have hP_len : (encWordNat P).length = patSpace := by
    rw [encWordNat_length, edCliquePattern_length_of_len S hSlen]
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [hk1]
  obtain ⟨z1, hz1_exec, hz1_post, _⟩ :=
    ExecWithin.rename_post hfHost_inj
      (edBodyPreCode_exec G hk hit (w := w) (inBase := inBase) (workBase := workBase)
        (outBase := outBase) (textBase := textBase) (idxBase := idxBase)
        (qWorkBase := qWorkBase) (total := G.dim ^ (k - 2)) (iter := it)
        (found := z.regs ⟨12, by omega⟩) (x := z.comap fHost)
        (by simpa [Data.comap, fHost] using hz2)
        (by simpa [Data.comap, fHost] using hz3)
        (by simpa [Data.comap, fHost] using hz4)
        (by simpa [Data.comap, fHost] using hz5)
        (by simpa [Data.comap, fHost] using hz6)
        (by simpa [Data.comap, fHost] using hz7)
        (by simpa [Data.comap, fHost] using hz8)
        (by simpa [Data.comap, fHost] using hz9)
        (by simpa [Data.comap, fHost] using hz10)
        (by simpa [Data.comap, fHost] using hz11) rfl
        (by simpa [Data.comap, fHost] using hz13)
        (by simpa [Data.comap_mem] using hzG) hin hfit_pre)
  obtain ⟨hz1_2, hz1_3, hz1_4, hz1_5, hz1_6, hz1_7, hz1_8, hz1_9, hz1_10, hz1_11, hz1_12,
    hz1_13, _, hz1_14iff, hz1_pat, hz1_mfr⟩ := hz1_post
  have hz1_G : MemHolds z1.mem inBase G.enc :=
    hzG.of_eq_on fun a _ ha2 ↦ by
      have h := hz1_mfr a (fun ⟨hge, _⟩ ↦ Nat.not_le_of_lt (Nat.lt_of_lt_of_le ha2 hin) hge)
      simpa [Data.comap_mem] using h
  have hz1_rep : (T, idxBase, z1.mem) ∈ idx.rep :=
    idx.rep_frame T idxBase z.mem z1.mem (fun a ha1 _ ↦ by
      have hle : workBase + (k - 2) + patSpace ≤ idxBase :=
        Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ textLen)
      have h := hz1_mfr a (fun ⟨_, hlt'⟩ ↦ Nat.not_le_of_lt hlt' (Nat.le_trans hle ha1))
      simpa [Data.comap_mem] using h) hzRep
  have hfit_q : Fits w (max (max (idxBase + idx.idxSpace T) (patBase + (encWordNat P).length))
      (max (outBase + 1) (qWorkBase + idx.workSpace T P)) + idx.queryWordBound T P + 1) := by
    have h1 : idxBase + idx.idxSpace T ≤ qWorkBase := Nat.add_le_add_left hsp idxBase
    have h2 : patBase + (encWordNat P).length ≤ qWorkBase := by
      rw [hP_len]
      exact Nat.le_trans (Nat.le_add_right _ 1)
        (Nat.le_trans (Nat.le_add_right _ textLen) (Nat.le_add_right _ cap))
    have h3 : outBase + 1 ≤ qWorkBase :=
      Nat.le_trans (Nat.le_add_right _ textLen) (Nat.le_add_right _ cap)
    have h4 : qWorkBase + idx.workSpace T P ≤ qWorkBase + maxQW :=
      Nat.add_le_add_left hqw_le qWorkBase
    have hmax : max (max (idxBase + idx.idxSpace T) (patBase + (encWordNat P).length))
        (max (outBase + 1) (qWorkBase + idx.workSpace T P)) ≤ qWorkBase + maxQW :=
      max_le (max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_right _ _)))
        (max_le (h3.trans (Nat.le_add_right _ _)) h4)
    exact hfit_qmax.of_le (by
      have hqwb : qWorkBase = workBase + (k - 2) + patSpace + 1 + textLen + cap := rfl
      rw [hqwb] at hmax; omega)
  obtain ⟨z2, hz2_exec, hz2_host, hz2_11, hz2_12le, hz2_12iff, hz2_rep, hz2_mfr⟩ :=
    edBodyPostCode_exec idx T P (w := w) (patBase := patBase) (outBase := outBase)
      (idxBase := idxBase) (qWorkBase := qWorkBase) (iter := it)
      (found := z.regs ⟨12, by omega⟩) (ok := z1.regs ⟨14, by omega⟩) (x := z1)
      (by simpa [Data.comap, fHost] using hz1_4) (by simpa [Data.comap, fHost] using hz1_5)
      (by simpa [Data.comap, fHost] using hz1_7) (by simpa [Data.comap, fHost] using hz1_9)
      (by simpa [Data.comap, fHost] using hz1_11) (by simpa [Data.comap, fHost] using hz1_12)
      rfl hz12le hz1_rep
      (fun h14 ↦ by
        obtain ⟨h15, hm⟩ := hz1_pat (by simpa [Data.comap, fHost] using h14)
        exact ⟨by simpa [Data.comap, fHost, P, S] using h15,
          by simpa only [Data.comap_mem] using hm⟩)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      hfit_q hfit_it hP_vals
  have hz2_G : MemHolds z2.mem inBase G.enc :=
    hz1_G.of_eq_on fun a _ ha2 ↦ by
      have hlt_wb : a < workBase := Nat.lt_of_lt_of_le ha2 hin
      have hlt_ob : a < outBase := Nat.lt_of_lt_of_le hlt_wb
        (Nat.le_trans (Nat.le_add_right _ (k - 2)) (Nat.le_add_right _ patSpace))
      have hlt_ib : a < idxBase := Nat.lt_of_lt_of_le hlt_ob
        (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ textLen))
      have hlt_qw : a < qWorkBase := Nat.lt_of_lt_of_le hlt_ib (Nat.le_add_right _ cap)
      exact hz2_mfr a (fun ⟨h, _⟩ ↦ Nat.not_le_of_lt hlt_ib h) (Nat.ne_of_lt hlt_ob)
        (fun ⟨h, _⟩ ↦ Nat.not_le_of_lt hlt_qw h)
  have hkr : ∀ (i : Fin 50), i.val ≠ 11 → i.val ≠ 12 → i.val ≠ 16 → i.val ≠ 17 →
      ∀ {v}, (z1.comap fHost).regs i = v → z2.regs ⟨i.val, by omega⟩ = v :=
    fun i h1 h2 h3 h4 _ hv ↦ by
      rw [hz2_host i h1 h2 h3 h4]; simpa [Data.comap, fHost] using hv
  have h14_iff : z1.regs ⟨14, by omega⟩ = 1 ↔ G.toSimpleGraph.IsNClique (k - 2) S.toFinset := by
    simpa [Data.comap, fHost] using hz1_14iff
  refine ⟨z2, (hz1_exec.seq hz2_exec).mono (by omega),
    hkr ⟨2, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_2,
    hkr ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_3,
    hkr ⟨4, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_4,
    hkr ⟨5, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_5,
    hkr ⟨6, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_6,
    hkr ⟨7, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_7,
    hkr ⟨8, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_8,
    hkr ⟨9, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_9,
    hkr ⟨10, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_10,
    hz2_11,
    hkr ⟨13, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_13,
    hz2_12le, by rw [hz2_12iff, h14_iff], hz2_G, hz2_rep⟩

/-- Unconditional reduction (`main.tex:445-450`): any `WordRAMOnlineIndex` for ED-string matching
whose index footprint on `edCliqueText G k` fits inside `spaceCoeff * (G.dim + 1) ^ spaceExp`
yields a verified `WordRAMDecider (HasKClique k) GraphInput.enc` running in time
`edCliqueDeciderTime k spaceExp G`. -/
def edCliqueDeciderOfIndex {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (EDString ℕ) (List ℕ) Bool
      edOccursBool encEDStringNat encWordNat encBool1 tPrep tQuery)
    {k spaceCoeff spaceExp : ℕ} (hk : 3 ≤ k) (hsc : 1 ≤ spaceCoeff)
    (hSpace : ∀ G : GraphInput,
      idx.idxSpace (edCliqueText G.toSimpleGraph k) ≤ spaceCoeff * (G.dim + 1) ^ spaceExp) :
    WordRAMDecider (HasKClique k) GraphInput.enc
      (edCliqueDeciderTime k spaceExp (tPrep := tPrep) (tQuery := tQuery)) where
  r := 50 + idx.rPrep + idx.rQuery
  hr := by omega
  code := edCliqueDeciderCode k spaceCoeff spaceExp idx.hrPrep idx.hrQuery idx.prepCode
    idx.queryCode
  randFree := by
    have hs := edSetupPrefixCode_isRandFree k spaceCoeff spaceExp
    have hb := edBodyPreCode_isRandFree
    have hp := idx.prep_randFree
    have hq := idx.query_randFree
    simp [edCliqueDeciderCode, edCallPrepCode, edBodyPostCode, Code.IsRandFree,
      code_isRandFree_rename, hs, hb, hp, hq]
  noWidth := by
    have hs := edSetupPrefixCode_noWidth k spaceCoeff spaceExp
    have hb := edBodyPreCode_noWidth
    have hp := idx.prep_noWidth
    have hq := idx.query_noWidth
    simp [edCliqueDeciderCode, edCallPrepCode, edBodyPostCode, Code.ReadsWidth, Op.ReadsWidth,
      Op.bin, code_readsWidth_rename, hs, hb, hp, hq]
  workSpace := fun G ↦
    (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 +
      (encEDStringNat (edCliqueText G.toSimpleGraph k)).length +
      spaceCoeff * (G.dim + 1) ^ spaceExp + edMaxQWorkSpace idx k G
  wordBound := fun G ↦
    G.dim ^ (k - 2) + 2 * G.dim + 3 * k + spaceCoeff + spaceExp +
      idx.prepWordBound (edCliqueText G.toSimpleGraph k) + edMaxQWordBound idx k G +
      listMax (encEDStringNat (edCliqueText G.toSimpleGraph k)) +
      (edAllPats G.dim (k - 2)).foldr (fun P acc ↦ max (listMax (encWordNat P)) acc) 0 + 30
  exec := fun G w inBase workBase x hr0 _ hr2 hG hin hfit _ ↦ by
    have hrP := idx.hrPrep
    have hrQ := idx.hrQuery
    let fHost : Fin 50 → Fin (50 + idx.rPrep + idx.rQuery) := fun i ↦ ⟨i.val, by omega⟩
    have hfHost_inj : Function.Injective fHost := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [fHost] at this; omega)
    set n := G.dim
    set T := edCliqueText G.toSimpleGraph k
    set patSpace := 2 * ((k - 1) * n + 3 * (k - 2)) + 6
    set patBase := workBase + (k - 2)
    set outBase := patBase + patSpace
    set textBase := outBase + 1
    set textLen := (encEDStringNat T).length
    set idxBase := textBase + textLen
    set cap := spaceCoeff * (n + 1) ^ spaceExp
    set qWorkBase := idxBase + cap
    have hfit_raw : Fits w (workBase + ((k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 +
        (encEDStringNat (edCliqueText G.toSimpleGraph k)).length +
        spaceCoeff * (G.dim + 1) ^ spaceExp + edMaxQWorkSpace idx k G) +
        (G.dim ^ (k - 2) + 2 * G.dim + 3 * k + spaceCoeff + spaceExp +
        idx.prepWordBound (edCliqueText G.toSimpleGraph k) + edMaxQWordBound idx k G +
        listMax (encEDStringNat (edCliqueText G.toSimpleGraph k)) +
        (edAllPats G.dim (k - 2)).foldr (fun P acc ↦ max (listMax (encWordNat P)) acc) 0 + 30) +
        1) := hfit
    have hfit_set : Fits w (workBase + ((k - 2) + patSpace + 1 + textLen + cap +
        edMaxQWorkSpace idx k G) + (n ^ (k - 2) + 2 * n + 3 * k + spaceCoeff + spaceExp +
        idx.prepWordBound T + edMaxQWordBound idx k G + listMax (encEDStringNat T) +
        (edAllPats n (k - 2)).foldr (fun P acc ↦ max (listMax (encWordNat P)) acc) 0 + 30) +
        1) := hfit
    have hsp : idx.idxSpace T ≤ cap := hSpace G
    -- Step 1: host setup (`edSetupPrefixCode`)
    obtain ⟨x1, hx1_exec, hx1_post, _⟩ :=
      ExecWithin.rename_post hfHost_inj
        (edSetupPrefixCode_exec G (k := k) (spaceExp := spaceExp) (by clear * - hk; omega) hsc
          (w := w) (inBase := inBase) (workBase := workBase) (x := x.comap fHost)
          (by simpa [Data.comap, fHost] using hr0)
          (by simpa [Data.comap, fHost] using hr2)
          (by simpa [Data.comap_mem] using hG) hin
          (hfit_raw.of_le (by clear * -; omega)))
    obtain ⟨hx1_2, hx1_3, hx1_4, hx1_5, hx1_6, hx1_7, hx1_8, hx1_9, hx1_10, hx1_11, hx1_12,
      hx1_13, hx1_14, hx1_T, hx1_mfr⟩ := hx1_post
    have hx1_G : MemHolds x1.mem inBase G.enc :=
      hG.of_eq_on fun a _ ha2 ↦ by
        have hlt_tb : a < textBase := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha2 hin)
          (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (k - 2)) (Nat.le_add_right _ patSpace))
            (Nat.le_add_right _ 1))
        have h := hx1_mfr a (fun ⟨hge, _⟩ ↦ Nat.not_le_of_lt hlt_tb hge)
        simpa [Data.comap_mem] using h
    -- Step 2: index preprocessing (`edCallPrepCode`)
    have hT_vals : ∀ v ∈ encEDStringNat T, Fits w v := fun v hv ↦
      hfit_set.of_le (le_trans (le_listMax hv) (by clear * -; omega))
    obtain ⟨x2, hx2_exec, hx2_host, hx2_rep, hx2_mfr⟩ :=
      edCallPrepCode_exec idx T (w := w) (textBase := textBase) (idxBase := idxBase) (x := x1)
        (by simpa [Data.comap, fHost] using hx1_6)
        (by simpa [Data.comap, fHost] using hx1_7)
        (by simpa [Data.comap, fHost] using hx1_14)
        (by simpa [Data.comap_mem] using hx1_T)
        (Or.inl (le_refl _))
        (hfit_set.of_le (by
          have h1 : textBase + textLen ≤ idxBase + cap := Nat.le_add_right _ _
          have h2 : idxBase + idx.idxSpace T ≤ idxBase + cap := Nat.add_le_add_left hsp _
          have h3 : max (textBase + textLen) (idxBase + idx.idxSpace T) ≤ idxBase + cap :=
            max_le h1 h2
          have h4 : idxBase + cap = workBase + (k - 2) + patSpace + 1 + textLen + cap := rfl
          rw [h4] at h3; clear * - h3; omega))
        hT_vals
    have hx2_G : MemHolds x2.mem inBase G.enc :=
      hx1_G.of_eq_on fun a _ ha2 ↦ by
        have hlt_ib : a < idxBase := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha2 hin)
          (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (k - 2)) (Nat.le_add_right _ patSpace))
            (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ textLen)))
        exact hx2_mfr a (fun ⟨h, _⟩ ↦ Nat.not_le_of_lt hlt_ib h)
    -- Step 3: loop over `iter = 0 .. n^(k - 2) - 1`
    let Inv : ℕ → Data (50 + idx.rPrep + idx.rQuery) → Prop := fun j z ↦
      z.regs ⟨2, by omega⟩ = workBase ∧ z.regs ⟨3, by omega⟩ = n ∧
      z.regs ⟨4, by omega⟩ = patBase ∧ z.regs ⟨5, by omega⟩ = outBase ∧
      z.regs ⟨6, by omega⟩ = textBase ∧ z.regs ⟨7, by omega⟩ = idxBase ∧
      z.regs ⟨8, by omega⟩ = inBase ∧ z.regs ⟨9, by omega⟩ = qWorkBase ∧
      z.regs ⟨10, by omega⟩ = n ^ (k - 2) ∧ z.regs ⟨13, by omega⟩ = k - 2 ∧
      z.regs ⟨12, by omega⟩ ≤ 1 ∧
      (z.regs ⟨12, by omega⟩ = 1 ↔ ∃ it < j, ∃ hn : 0 < n,
        G.toSimpleGraph.IsNClique (k - 2) (edTupleFin n (k - 2) it hn).toFinset ∧
        T.Occurs (edCliquePattern n (edTupleFin n (k - 2) it hn))) ∧
      MemHolds z.mem inBase G.enc ∧ (T, idxBase, z.mem) ∈ idx.rep
    have hx2_11 : x2.regs ⟨11, by omega⟩ = 0 := by
      rw [hx2_host ⟨11, by decide⟩]; simpa [Data.comap, fHost] using hx1_11
    have hloop := ExecWithin.loop_count (B := .standard) (w := w)
      (N := n ^ (k - 2))
      (T := 14 * k * n + 20 * k * k + 80 * k + 116 + edMaxQTime (tQuery := tQuery) k G)
      (index := ⟨11, by omega⟩) (limit := ⟨10, by omega⟩)
      (body := .seq (edBodyPreCode.rename fHost)
        (edBodyPostCode idx.rPrep idx.rQuery idx.hrQuery idx.queryCode))
      Inv (fun z hz ↦ hz.2.2.2.2.2.2.2.2.1)
      (fun z hz hlt ↦ by
        obtain ⟨hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz13, hz12le, hz12iff, hzG, hzRep⟩ :=
          hz
        set it := z.regs ⟨11, by omega⟩
        have hn : 0 < n := by
          by_contra h
          have h0 : n = 0 := by clear * - h; omega
          rw [h0, zero_pow (by clear * - hk; omega)] at hlt; exact Nat.not_lt_zero _ hlt
        set S := edTupleFin n (k - 2) it hn
        set P := edCliquePattern n S
        have hSlen : S.length = k - 2 := edTupleFin_length n (k - 2) it hn
        have hPmem : P ∈ edAllPats n (k - 2) :=
          mem_edAllPats S hSlen hlt (edTupleFin_map_val n (k - 2) it hn)
        have hP_vals : ∀ v ∈ encWordNat P, Fits w v := fun v hv ↦ by
          have h1 : v ≤ listMax (encWordNat P) := le_listMax hv
          have h2 : listMax (encWordNat P) ≤
              (edAllPats n (k - 2)).foldr (fun Q acc ↦ max (listMax (encWordNat Q)) acc) 0 :=
            le_foldr_max (fun Q ↦ listMax (encWordNat Q)) hPmem
          exact hfit_set.of_le (by clear * - h1 h2; omega)
        obtain ⟨z2, hz2_exec, hz2_2, hz2_3, hz2_4, hz2_5, hz2_6, hz2_7, hz2_8, hz2_9, hz2_10,
          hz2_11, hz2_13, hz2_12le, hz2_12iff, hz2_G, hz2_rep⟩ :=
          edCliqueLoopStep_exec idx G T
            (maxQT := edMaxQTime (tQuery := tQuery) k G)
            (maxQW := edMaxQWorkSpace idx k G)
            (maxQWB := edMaxQWordBound idx k G)
            hk hn hlt hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 rfl hz13
            hz12le hzG hin hzRep hsp
            (le_foldr_max (fun Q ↦ tQuery T Q) hPmem)
            (le_foldr_max (fun Q ↦ idx.workSpace T Q) hPmem)
            (le_foldr_max (fun Q ↦ idx.queryWordBound T Q) hPmem)
            (hfit_raw.of_le (by
              have hlt' : it < G.dim ^ (k - 2) := hlt
              have h1 := le_max_left it
                (workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6))
              have h2 := le_max_right it
                (workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6))
              clear * - hlt' h1 h2; omega))
            (hfit_set.of_le (by
              have hnd : G.dim = n := rfl
              rw [hnd]; clear * -; omega))
            (hfit_set.of_le (by clear * - hlt; omega)) hP_vals
        refine ⟨z2, hz2_exec, ⟨hz2_2, hz2_3, hz2_4, hz2_5, hz2_6, hz2_7, hz2_8, hz2_9, hz2_10,
          hz2_13, hz2_12le, ?_, hz2_G, hz2_rep⟩, hz2_11⟩
        rw [hz2_12iff, hz12iff]
        constructor
        · rintro (⟨it', hit', hn', hcl', hocc'⟩ | ⟨hcl, hocc⟩)
          · exact ⟨it', Nat.lt_succ_of_lt hit', hn', hcl', hocc'⟩
          · exact ⟨it, Nat.lt_succ_self it, hn, hcl, hocc⟩
        · rintro ⟨it', hit', hn', hcl', hocc'⟩
          by_cases heq : it' = it
          · subst heq; exact Or.inr ⟨hcl', hocc'⟩
          · exact Or.inl ⟨it', Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hit') heq,
              hn', hcl', hocc'⟩)
      (x := x2)
      (by rw [hx2_11]; exact Nat.zero_le _)
      ⟨by rw [hx2_host ⟨2, by decide⟩]; simpa [Data.comap, fHost] using hx1_2,
       by rw [hx2_host ⟨3, by decide⟩]; simpa [Data.comap, fHost] using hx1_3,
       by rw [hx2_host ⟨4, by decide⟩]; simpa [Data.comap, fHost] using hx1_4,
       by rw [hx2_host ⟨5, by decide⟩]; simpa [Data.comap, fHost] using hx1_5,
       by rw [hx2_host ⟨6, by decide⟩]; simpa [Data.comap, fHost] using hx1_6,
       by rw [hx2_host ⟨7, by decide⟩]; simpa [Data.comap, fHost] using hx1_7,
       by rw [hx2_host ⟨8, by decide⟩]; simpa [Data.comap, fHost] using hx1_8,
       by rw [hx2_host ⟨9, by decide⟩]; simpa [Data.comap, fHost] using hx1_9,
       by rw [hx2_host ⟨10, by decide⟩]; simpa [Data.comap, fHost] using hx1_10,
       by rw [hx2_host ⟨13, by decide⟩]; simpa [Data.comap, fHost] using hx1_13,
       by rw [hx2_host ⟨12, by decide⟩]; have h0 : x1.regs ⟨12, by omega⟩ = 0 := by
            simpa [Data.comap, fHost] using hx1_12
          rw [h0]; exact Nat.zero_le 1,
       by rw [hx2_host ⟨12, by decide⟩]; have h0 : x1.regs ⟨12, by omega⟩ = 0 := by
            simpa [Data.comap, fHost] using hx1_12
          simp [h0, hx2_11],
       hx2_G, hx2_rep⟩
    obtain ⟨x3, hx3_exec, hx3_inv, _⟩ := hloop
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hx3_12le, hx3_12iff, _, _⟩ := hx3_inv
    -- Step 4: copy `r12` into `r0`
    set y := x3.set ⟨0, by omega⟩ (x3.regs ⟨12, by omega⟩)
    have hcopy : ExecWithin (B := .standard) w
        (.op (.copy ⟨0, by omega⟩ ⟨12, by omega⟩)) x3 y 1 :=
      (Exec.copy (B := .standard) (w := w) (x := x3)
        (d := ⟨0, by omega⟩) (s := ⟨12, by omega⟩)).within
    refine ⟨y, (hx1_exec.seq (hx2_exec.seq (hx3_exec.seq hcopy))).mono ?_, ?_, ?_⟩
    · simp only [edCliqueDeciderTime, n, T, hx2_11, Nat.sub_zero]
      have hmul : G.dim ^ (k - 2) * (14 * k * G.dim + 20 * k * k + 80 * k + 116 +
          edMaxQTime (tQuery := tQuery) k G + 2) ≤
          G.dim ^ (k - 2) * (14 * k * G.dim + 20 * k * k + 80 * k + 120 +
            edMaxQTime (tQuery := tQuery) k G) :=
        Nat.mul_le_mul_left _ (by clear * -; omega)
      clear * - hmul; omega
    · simp [y, Data.set, Function.update, hx3_12le]
    · simp only [y, Data.set, Function.update_self, hx3_12iff]
      constructor
      · rintro ⟨it, _, hn, hcl, hocc⟩
        have hred := (lemma_ed_reduction (by clear * - hk; omega) G.toSimpleGraph
          (edTupleFin n (k - 2) it hn) (edTupleFin_length n (k - 2) it hn) hcl).mp hocc
        obtain ⟨u, v, hKcl⟩ := hred
        exact ⟨insert u (insert v (edTupleFin n (k - 2) it hn).toFinset), hKcl⟩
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
          have hocc : T.Occurs (edCliquePattern n S) :=
            (lemma_ed_reduction (by clear * - hk; omega) G.toSimpleGraph S hSlen hScl).mpr
              ⟨u, v, hK_eq.symm ▸ hKcl⟩
          obtain ⟨it, hit, hmap⟩ := tupleOfIter_surj S
          rw [hSlen] at hit hmap
          have hSeq : edTupleFin n (k - 2) it hn = S := by
            apply List.ext_getElem
            · rw [edTupleFin_length, hSlen]
            · intro j hj₁ hj₂
              apply Fin.ext
              have hget := congrArg (fun l : List ℕ ↦ l[j]?) hmap
              rw [List.getElem?_eq_getElem
                  (by simp only [tupleOfIter_length]; clear * - hj₁ hj₂ hSlen; omega),
                List.getElem?_eq_getElem
                  (by simp only [List.length_map]; clear * - hj₁ hj₂ hSlen; omega)] at hget
              have hval := Option.some.inj hget
              simpa [edTupleFin_eq, tupleOfIter_eq] using hval
          exact ⟨it, hit, hn, by rwa [hSeq], by rwa [hSeq]⟩

/-- **Theorem 14** (`main.tex:441-450`): Assuming the combinatorial `$k$-Clique` conjecture
(**Conjecture 8**, `KCliqueConjecture C`), no combinatorial (`C`-class) Word-RAM index for
ED-string pattern matching (`EDString.Occurs`) preprocesses `T` in polynomial time
`O((T.size + 1)^b)` and answers pattern queries in time
`O((T.length + 1)^d * (P.length + 1)^{2 - ε})` for any constants `b, d` and `ε > 0`. -/
theorem theorem_ed_indexing_kclique_lower_bound
    (C : WordRAMClass) (hKC : KCliqueConjecture C)
    {ε : ℝ} (hε : 0 < ε) {b d : ℕ} {Cp Cq : ℝ}
    {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (EDString ℕ) (List ℕ) Bool
      edOccursBool encEDStringNat encWordNat encBool1 tPrep tQuery)
    (hInC : idx.InClass C)
    (hClosed : ∀ (k spaceCoeff spaceExp : ℕ), 3 ≤ k → 1 ≤ spaceCoeff → idx.InClass C →
      C (edCliqueDeciderCode k spaceCoeff spaceExp idx.hrPrep idx.hrQuery
        idx.prepCode idx.queryCode))
    (hPrep : ∀ T : EDString ℕ, (tPrep T : ℝ) ≤ Cp * ((T.size : ℝ) + 1) ^ b)
    (hQuery : ∀ (T : EDString ℕ) (P : List ℕ),
      (tQuery T P : ℝ) ≤ Cq * ((T.length : ℝ) + 1) ^ d * ((P.length : ℝ) + 1) ^ (2 - ε)) :
    False := by
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_one : ε' ≤ 1 := min_le_right _ _
  have h2ε'_nn : 0 ≤ 2 - ε' := by linarith
  set k : ℕ := max 4 (3 * b + 4)
  have hk3 : 3 ≤ k := by dsimp only [k]; omega
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk3b : 3 * b + 4 ≤ k := le_max_right _ _
  set spaceExp : ℕ := 3 * b
  set spaceCoeff : ℕ := max 1 (Nat.ceil (max Cp 0) * (4 * k) ^ b)
  have hsc1 : 1 ≤ spaceCoeff := le_max_left _ _
  have hPrepBound : ∀ G : GraphInput,
      (tPrep (edCliqueText G.toSimpleGraph k) : ℝ) ≤
        (spaceCoeff : ℝ) * ((G.dim : ℝ) + 1) ^ (3 * b) := by
    intro G
    set T := edCliqueText G.toSimpleGraph k
    have hSz_nat : T.size + 1 ≤ 4 * k * (G.dim + 1) ^ 3 :=
      edCliqueText_size_bound (by omega) G.toSimpleGraph
    have hSz : (T.size : ℝ) + 1 ≤ (4 * k : ℝ) * ((G.dim : ℝ) + 1) ^ 3 := by
      exact_mod_cast hSz_nat
    have hCp : Cp ≤ (Nat.ceil (max Cp 0) : ℝ) :=
      (le_max_left Cp 0).trans (Nat.le_ceil (max Cp 0))
    have hsc_ge : (Nat.ceil (max Cp 0) : ℝ) * (4 * k : ℝ) ^ b ≤ (spaceCoeff : ℝ) := by
      have hnat : Nat.ceil (max Cp 0) * (4 * k) ^ b ≤ spaceCoeff := le_max_right _ _
      exact_mod_cast hnat
    have hpow : ((T.size : ℝ) + 1) ^ b ≤ (4 * k : ℝ) ^ b * ((G.dim : ℝ) + 1) ^ (3 * b) := by
      calc ((T.size : ℝ) + 1) ^ b
          ≤ ((4 * k : ℝ) * ((G.dim : ℝ) + 1) ^ 3) ^ b := pow_le_pow_left₀ (by positivity) hSz b
        _ = (4 * k : ℝ) ^ b * (((G.dim : ℝ) + 1) ^ 3) ^ b := mul_pow _ _ _
        _ = (4 * k : ℝ) ^ b * ((G.dim : ℝ) + 1) ^ (3 * b) := by rw [← pow_mul]
    calc (tPrep T : ℝ)
        ≤ Cp * ((T.size : ℝ) + 1) ^ b := hPrep T
      _ ≤ (Nat.ceil (max Cp 0) : ℝ) * ((T.size : ℝ) + 1) ^ b :=
          mul_le_mul_of_nonneg_right hCp (by positivity)
      _ ≤ (Nat.ceil (max Cp 0) : ℝ) * ((4 * k : ℝ) ^ b * ((G.dim : ℝ) + 1) ^ (3 * b)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((Nat.ceil (max Cp 0) : ℝ) * (4 * k : ℝ) ^ b) * ((G.dim : ℝ) + 1) ^ (3 * b) := by ring
      _ ≤ (spaceCoeff : ℝ) * ((G.dim : ℝ) + 1) ^ (3 * b) :=
          mul_le_mul_of_nonneg_right hsc_ge (by positivity)
  have hSpace : ∀ G : GraphInput,
      idx.idxSpace (edCliqueText G.toSimpleGraph k) ≤ spaceCoeff * (G.dim + 1) ^ spaceExp := by
    intro G
    have h1 : (idx.idxSpace (edCliqueText G.toSimpleGraph k) : ℝ) ≤
        (tPrep (edCliqueText G.toSimpleGraph k) : ℝ) := by
      exact_mod_cast idx.idxSpace_le (edCliqueText G.toSimpleGraph k)
    have h2 : (idx.idxSpace (edCliqueText G.toSimpleGraph k) : ℝ) ≤
        (spaceCoeff * (G.dim + 1) ^ spaceExp : ℕ) := by
      simpa [spaceExp] using h1.trans (hPrepBound G)
    exact_mod_cast h2
  set CqPos : ℝ := max Cq 0
  set Kq : ℝ := CqPos * (2 * (k : ℝ)) ^ d * (8 * (k : ℝ)) ^ (2 : ℝ)
  set K : ℝ := (30 * (k + 1) + 100 * (k + 1) + 80 * (k + 1) + 4 * spaceExp + 4 * k + 140 +
    spaceCoeff + 14 * k + 20 * k * k + 80 * k + 120 : ℝ) + Kq + 1
  have hK_pos : 0 < K := by positivity
  let dec := edCliqueDeciderOfIndex idx hk3 hsc1 hSpace
  refine hKC k hk3 ε' hε'_pos K hK_pos
    (edCliqueDeciderTime k spaceExp (tPrep := tPrep) (tQuery := tQuery))
    dec (hClosed k spaceCoeff spaceExp hk3 hsc1 hInC) ?_
  intro G
  set nR : ℝ := (G.dim : ℝ) + 1
  have hn1 : 1 ≤ nR := by dsimp only [nR]; linarith [(Nat.cast_nonneg G.dim : (0 : ℝ) ≤ _)]
  have hn_pos : 0 < nR := by linarith
  have hk_sub_ge3 : (3 : ℝ) ≤ (k : ℝ) - ε' := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  have hk_sub_ge3b : ((3 * b : ℕ) : ℝ) ≤ (k : ℝ) - ε' := by
    have : ((3 * b : ℕ) : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast hk3b
    linarith
  have hk_sub_ge_k1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) - ε' := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : (k - 1) + 1 = k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hpow_le : ∀ m : ℕ, (m : ℝ) ≤ (k : ℝ) - ε' → nR ^ m ≤ nR ^ ((k : ℝ) - ε') := fun m hm ↦ by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hm
  have h1_le : (1 : ℝ) ≤ nR ^ ((k : ℝ) - ε') := Real.one_le_rpow hn1 (by linarith)
  have h2_le : nR ^ 2 ≤ nR ^ ((k : ℝ) - ε') := hpow_le 2 (by norm_num; linarith)
  have h3_le : nR ^ 3 ≤ nR ^ ((k : ℝ) - ε') := hpow_le 3 hk_sub_ge3
  have h3b_le : nR ^ (3 * b) ≤ nR ^ ((k : ℝ) - ε') := hpow_le (3 * b) hk_sub_ge3b
  have hk1_le : nR ^ (k - 1) ≤ nR ^ ((k : ℝ) - ε') := hpow_le (k - 1) hk_sub_ge_k1
  have hk2_le : nR ^ (k - 2) ≤ nR ^ ((k : ℝ) - ε') :=
    hpow_le (k - 2) (by
      have : ((k - 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k - 2 ≤ k - 1)
      linarith)
  -- Bound `edMaxQTime` over all patterns in `edAllPats G.dim (k - 2)`
  have hmaxQ : (edMaxQTime (tQuery := tQuery) k G : ℝ) ≤ Kq * nR ^ (2 - ε') := by
    have hfold : ∀ ls : List (List ℕ),
        (∀ P ∈ ls, (tQuery (edCliqueText G.toSimpleGraph k) P : ℝ) ≤ Kq * nR ^ (2 - ε')) →
        ((ls.foldr (fun P acc ↦ max (tQuery (edCliqueText G.toSimpleGraph k) P) acc) 0 : ℕ) : ℝ) ≤
          Kq * nR ^ (2 - ε') := by
      intro ls hls
      induction ls with
      | nil => simp only [List.foldr_nil, CharP.cast_eq_zero]; positivity
      | cons P rest ih =>
        simp only [List.foldr_cons, Nat.cast_max]
        exact max_le (hls P (by simp)) (ih fun Q hQ ↦ hls Q (List.mem_cons_of_mem _ hQ))
    apply hfold
    intro P hP
    have hPlen : (P.length : ℝ) + 1 ≤ 8 * (k : ℝ) * nR := by
      have hlen_nat : P.length = 2 * ((k - 1) * G.dim + 3 * (k - 2)) + 5 := by
        unfold edAllPats at hP
        by_cases hn0 : 0 < G.dim
        · simp only [hn0, ↓reduceDIte, List.mem_map, List.mem_range] at hP
          obtain ⟨it, _, rfl⟩ := hP
          rw [edCliquePattern_length_of_len (r := k - 2) _ (by simp)]
          have : k - 2 + 1 = k - 1 := by omega
          rw [this]
        · have hne : k - 2 ≠ 0 := by omega
          simp [hn0, hne] at hP
      have hnat : P.length + 1 ≤ 8 * k * (G.dim + 1) := by
        rw [hlen_nat]
        have hk1 : k - 1 ≤ k := by omega
        have hk2 : k - 2 ≤ k := by omega
        nlinarith only [hk3, hk1, hk2, Nat.zero_le G.dim]
      dsimp only [nR]; exact_mod_cast hnat
    have hTlen : ((edCliqueText G.toSimpleGraph k).length : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have hcor := (corollary_ed_reduction (k := k) (by omega) G.toSimpleGraph).1
      have hnat : (edCliqueText G.toSimpleGraph k).length + 1 ≤ 2 * k := by omega
      exact_mod_cast hnat
    have hTpow : (((edCliqueText G.toSimpleGraph k).length : ℝ) + 1) ^ d ≤ (2 * (k : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) hTlen d
    have hPpow : ((P.length : ℝ) + 1) ^ (2 - ε) ≤ (8 * (k : ℝ)) ^ (2 : ℝ) * nR ^ (2 - ε') := by
      have hP1 : (1 : ℝ) ≤ (P.length : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg P.length : (0 : ℝ) ≤ _)]
      have h8k1 : (1 : ℝ) ≤ 8 * (k : ℝ) := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        linarith
      calc ((P.length : ℝ) + 1) ^ (2 - ε)
          ≤ ((P.length : ℝ) + 1) ^ (2 - ε') :=
            Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
        _ ≤ (8 * (k : ℝ) * nR) ^ (2 - ε') :=
            Real.rpow_le_rpow (by positivity) hPlen h2ε'_nn
        _ = (8 * (k : ℝ)) ^ (2 - ε') * nR ^ (2 - ε') :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (8 * (k : ℝ)) ^ (2 : ℝ) * nR ^ (2 - ε') :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le h8k1 (by linarith)) (by positivity)
    have hCq : Cq ≤ CqPos := le_max_left _ _
    calc (tQuery (edCliqueText G.toSimpleGraph k) P : ℝ)
        ≤ Cq * (((edCliqueText G.toSimpleGraph k).length : ℝ) + 1) ^ d *
            ((P.length : ℝ) + 1) ^ (2 - ε) := hQuery _ P
      _ ≤ CqPos * (((edCliqueText G.toSimpleGraph k).length : ℝ) + 1) ^ d *
            ((P.length : ℝ) + 1) ^ (2 - ε) := by
          have : 0 ≤ (((edCliqueText G.toSimpleGraph k).length : ℝ) + 1) ^ d *
              ((P.length : ℝ) + 1) ^ (2 - ε) := by positivity
          nlinarith
      _ ≤ CqPos * (2 * (k : ℝ)) ^ d * ((8 * (k : ℝ)) ^ (2 : ℝ) * nR ^ (2 - ε')) := by
          have h1 : CqPos * (((edCliqueText G.toSimpleGraph k).length : ℝ) + 1) ^ d ≤
              CqPos * (2 * (k : ℝ)) ^ d :=
            mul_le_mul_of_nonneg_left hTpow (by positivity)
          exact mul_le_mul h1 hPpow (by positivity) (by positivity)
      _ = Kq * nR ^ (2 - ε') := by dsimp only [Kq]; ring
  -- Combine all terms of `edCliqueDeciderTime`
  have hnk2_le : ((G.dim : ℝ) ^ (k - 2)) ≤ nR ^ (k - 2) :=
    pow_le_pow_left₀ (by positivity) (by dsimp only [nR]; linarith) _
  have hnk2_mul_n : (G.dim : ℝ) ^ (k - 2) * (G.dim : ℝ) ≤ nR ^ ((k : ℝ) - ε') := by
    have h1 : (G.dim : ℝ) ^ (k - 2) * (G.dim : ℝ) ≤ nR ^ (k - 2) * nR :=
      mul_le_mul hnk2_le (by dsimp only [nR]; linarith) (by positivity) (by positivity)
    have h2 : nR ^ (k - 2) * nR = nR ^ (k - 1) := by
      have hk1 : k - 2 + 1 = k - 1 := by omega
      rw [← pow_succ, hk1]
    linarith [h1, h2, hk1_le]
  have hnk2_mul_q : (G.dim : ℝ) ^ (k - 2) * (edMaxQTime (tQuery := tQuery) k G : ℝ) ≤
      Kq * nR ^ ((k : ℝ) - ε') := by
    have h1 : (G.dim : ℝ) ^ (k - 2) * (edMaxQTime (tQuery := tQuery) k G : ℝ) ≤
        nR ^ (k - 2) * (Kq * nR ^ (2 - ε')) :=
      mul_le_mul hnk2_le hmaxQ (by positivity) (by positivity)
    have h2 : nR ^ (k - 2) * nR ^ (2 - ε') = nR ^ ((k : ℝ) - ε') := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
      congr 1
      have : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast (by omega : k - 2 + 2 = k)
      linarith
    calc _ ≤ nR ^ (k - 2) * (Kq * nR ^ (2 - ε')) := h1
      _ = Kq * (nR ^ (k - 2) * nR ^ (2 - ε')) := by ring
      _ = Kq * nR ^ ((k : ℝ) - ε') := by rw [h2]
  have hPrep_final : (tPrep (edCliqueText G.toSimpleGraph k) : ℝ) ≤
      (spaceCoeff : ℝ) * nR ^ ((k : ℝ) - ε') :=
    (hPrepBound G).trans (mul_le_mul_of_nonneg_left h3b_le (by positivity))
  simp only [edCliqueDeciderTime]
  push_cast
  have hgoal_expand : K * nR ^ ((k : ℝ) - ε') =
      (30 * ((k : ℝ) + 1)) * nR ^ ((k : ℝ) - ε') +
      (100 * ((k : ℝ) + 1)) * nR ^ ((k : ℝ) - ε') +
      (80 * ((k : ℝ) + 1) + 4 * (spaceExp : ℝ) + 4 * (k : ℝ) + 140) * nR ^ ((k : ℝ) - ε') +
      (spaceCoeff : ℝ) * nR ^ ((k : ℝ) - ε') +
      (14 * (k : ℝ)) * nR ^ ((k : ℝ) - ε') +
      (20 * (k : ℝ) * (k : ℝ) + 80 * (k : ℝ) + 120) * nR ^ ((k : ℝ) - ε') +
      Kq * nR ^ ((k : ℝ) - ε') + nR ^ ((k : ℝ) - ε') := by
    dsimp only [K]; ring
  have hterm1 : (30 * ((k : ℝ) + 1)) * nR ^ 3 ≤ (30 * ((k : ℝ) + 1)) * nR ^ ((k : ℝ) - ε') :=
    mul_le_mul_of_nonneg_left h3_le (by positivity)
  have hterm2 : (100 * ((k : ℝ) + 1)) * nR ^ 2 ≤ (100 * ((k : ℝ) + 1)) * nR ^ ((k : ℝ) - ε') :=
    mul_le_mul_of_nonneg_left h2_le (by positivity)
  have hterm3 : (80 * ((k : ℝ) + 1) + 4 * (spaceExp : ℝ) + 4 * (k : ℝ) + 140) ≤
      (80 * ((k : ℝ) + 1) + 4 * (spaceExp : ℝ) + 4 * (k : ℝ) + 140) * nR ^ ((k : ℝ) - ε') :=
    le_mul_of_one_le_right (by positivity) h1_le
  have hterm4 : (14 * (k : ℝ)) * ((G.dim : ℝ) ^ (k - 2) * (G.dim : ℝ)) ≤
      (14 * (k : ℝ)) * nR ^ ((k : ℝ) - ε') :=
    mul_le_mul_of_nonneg_left hnk2_mul_n (by positivity)
  have hterm5 : (20 * (k : ℝ) * (k : ℝ) + 80 * (k : ℝ) + 120) * (G.dim : ℝ) ^ (k - 2) ≤
      (20 * (k : ℝ) * (k : ℝ) + 80 * (k : ℝ) + 120) * nR ^ ((k : ℝ) - ε') :=
    mul_le_mul_of_nonneg_left (hnk2_le.trans hk2_le) (by positivity)
  have h_nn : (0 : ℝ) ≤ nR ^ ((k : ℝ) - ε') := by positivity
  rw [show ((G.dim : ℝ) + 1) ^ ((k : ℝ) - ε') = nR ^ ((k : ℝ) - ε') from rfl, hgoal_expand]
  dsimp only [nR] at hterm1 hterm2 hterm3 hterm4 hterm5 hPrep_final hnk2_mul_q h_nn ⊢
  nlinarith only [hterm1, hterm2, hterm3, hterm4, hterm5, hPrep_final, hnk2_mul_q, h_nn]

/-- Bare-exponent form of **Theorem 14** (`main.tex:441-450`): under `KCliqueConjecture C`, no
combinatorial (`C`-class) Word-RAM index for ED-string matching preprocesses `T` in `O(N^b)` time
and answers queries in `O(n^d * m^{2 - ε})` time for constants `b, d` and `ε > 0`. -/
theorem theorem_ed_indexing_kclique_lower_bound_bare
    (C : WordRAMClass) (hKC : KCliqueConjecture C)
    {ε : ℝ} (hε : 0 < ε) {b d : ℕ} {Cp Cq : ℝ} (hCp : 0 ≤ Cp) (hCq : 0 ≤ Cq)
    {tPrep : EDString ℕ → ℕ} {tQuery : EDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (EDString ℕ) (List ℕ) Bool
      edOccursBool encEDStringNat encWordNat encBool1 tPrep tQuery)
    (hInC : idx.InClass C)
    (hClosed : ∀ (k spaceCoeff spaceExp : ℕ), 3 ≤ k → 1 ≤ spaceCoeff → idx.InClass C →
      C (edCliqueDeciderCode k spaceCoeff spaceExp idx.hrPrep idx.hrQuery
        idx.prepCode idx.queryCode))
    (hPrep : ∀ T : EDString ℕ, (tPrep T : ℝ) ≤ Cp * (T.size : ℝ) ^ b)
    (hQuery : ∀ (T : EDString ℕ) (P : List ℕ),
      (tQuery T P : ℝ) ≤ Cq * (T.length : ℝ) ^ d * (P.length : ℝ) ^ (2 - ε)) :
    False := by
  refine theorem_ed_indexing_kclique_lower_bound C hKC (ε := min ε 1) (lt_min hε one_pos)
    (b := b) (d := d) (Cp := Cp) (Cq := Cq) idx hInC hClosed (fun T ↦ ?_) (fun T P ↦ ?_)
  · refine (hPrep T).trans (mul_le_mul_of_nonneg_left ?_ hCp)
    exact pow_le_pow_left₀ (by positivity) (by linarith) b
  · have hnn : 0 ≤ 2 - min ε 1 := by
      have : min ε 1 ≤ 1 := min_le_right _ _
      linarith
    have hTpow : (T.length : ℝ) ^ d ≤ ((T.length : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have hPpow : (P.length : ℝ) ^ (2 - ε) ≤ ((P.length : ℝ) + 1) ^ (2 - min ε 1) := by
      rcases Nat.eq_zero_or_pos P.length with h0 | hpos
      · rw [h0, Nat.cast_zero]
        by_cases he : 2 - ε = 0
        · rw [he, Real.rpow_zero]; exact Real.one_le_rpow (by norm_num) hnn
        · rw [Real.zero_rpow he]; exact Real.rpow_nonneg (by norm_num) _
      · have h1 : (1 : ℝ) ≤ P.length := by exact_mod_cast hpos
        calc (P.length : ℝ) ^ (2 - ε)
            ≤ (P.length : ℝ) ^ (2 - min ε 1) :=
              Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left ε 1])
          _ ≤ ((P.length : ℝ) + 1) ^ (2 - min ε 1) :=
              Real.rpow_le_rpow (by positivity) (by linarith) hnn
    calc (tQuery T P : ℝ)
        ≤ Cq * (T.length : ℝ) ^ d * (P.length : ℝ) ^ (2 - ε) := hQuery T P
      _ ≤ Cq * ((T.length : ℝ) + 1) ^ d * ((P.length : ℝ) + 1) ^ (2 - min ε 1) := by
          have h1 : Cq * (T.length : ℝ) ^ d ≤ Cq * ((T.length : ℝ) + 1) ^ d :=
            mul_le_mul_of_nonneg_left hTpow hCq
          exact mul_le_mul h1 hPpow (by positivity) (by positivity)

end Papers.arxiv_2607_08566
