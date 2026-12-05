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

public import Papers.arxiv_2607_08566.EDCliqueGadgets
public import Papers.arxiv_2607_08566.WordRAMIndex
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2: `$k$-clique` Conjecture and Verified Word-RAM Primitives

This module states **Conjecture 8** (`KCliqueConjecture`, `main.tex:343-345`) parameterized over a
`WordRAMClass`, implements reusable verified `Cslib.WordRAM.Code .standard` primitives shared by
the Theorem 11 (GD indexing) and Theorem 14 (ED indexing) reductions, and constructs a concrete
brute-force `$k$-clique` `WordRAMDecider` non-vacuity witness.

## Main definitions

* `Papers.arxiv_2607_08566.KCliqueConjecture`: **Conjecture 8** (`main.tex:343-345`).
* `Papers.arxiv_2607_08566.encBool1`: canonical 1-word Boolean answer encoding.
* `Papers.arxiv_2607_08566.tupleOfIter`: base-`n` decoding of an integer index into an `r`-tuple.
* `Papers.arxiv_2607_08566.writeZerosCode`, `Papers.arxiv_2607_08566.writeIncRangeCode`:
  linear-time Word-RAM writers for constant-zero runs and contiguous ranges `[lo, ..., lo+c-1]`.
* `Papers.arxiv_2607_08566.powCode`, `Papers.arxiv_2607_08566.intRootCode`:
  exact integer exponentiation and `max 1 ⌊n^{1/q}⌋` computation on the Word-RAM.
* `Papers.arxiv_2607_08566.unpackTupleCode`, `Papers.arxiv_2607_08566.checkTupleCliqueCode`:
  base-`n` tuple enumeration and `O(r^2)` clique verification.

## Main results

* `Papers.arxiv_2607_08566.tupleOfIter_surj`,
  `Papers.arxiv_2607_08566.pairwise_adj_iff_isNClique`: exact combinatorial bridge from base-`n`
  enumeration to `SimpleGraph.IsNClique`.
* `Papers.arxiv_2607_08566.writeZerosCode_exec`,
  `Papers.arxiv_2607_08566.writeIncRangeCode_exec`,
  `Papers.arxiv_2607_08566.powCode_exec`, `Papers.arxiv_2607_08566.intRootCode_exec`,
  `Papers.arxiv_2607_08566.unpackTupleCode_exec`,
  `Papers.arxiv_2607_08566.checkTupleCliqueCode_exec`: verified correctness, memory framing, and
  instruction bounds.
* `Papers.arxiv_2607_08566.kclique_bruteforce_decider`: concrete non-vacuity inhabitant of
  `WordRAMDecider (HasKClique k) GraphInput.enc` running in `O(k^2 * (n + 1)^k)` instructions.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-! ### 0. Reusable WP loop, offset-bank, and renaming helpers -/

/-- Weakest-precondition wrapper for `ExecWithin.loop_count` that unifies `body` directly from the
`WP` goal. -/
theorem wp_loop_count {w r N T : ℕ} {index limit : Fin r} {body : Code .standard r}
    {x : Data r} {Q : Data r → ℕ → Prop} (P : ℕ → Data r → Prop)
    (hlim : ∀ y, P (y.regs index) y → y.regs limit = N)
    (hstep : ∀ y, P (y.regs index) y → y.regs index < N →
      WP w body y fun z t ↦ t ≤ T ∧ P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1)
    (hle : x.regs index ≤ N) (hinit : P (x.regs index) x)
    (hpost : ∀ y, P N y → y.regs index = N → Q y ((N - x.regs index) * (T + 2) + 2)) :
    WP w (.loop (.lt index limit) body) x Q := by
  obtain ⟨y, hy, hPy, hyi⟩ := ExecWithin.loop_count (B := .standard) (w := w) (N := N) (T := T)
    (index := index) (limit := limit) P hlim
    (fun y hy hlt ↦ WP.exists_execWithin (hstep y hy hlt))
    hle hinit
  exact WP.of_execWithin hy (hpost y hPy hyi)

/-- Helper for register-frame proofs with contiguous offset register banks `j ↦ j + off`. -/
theorem offsetMap_ne {r s off : ℕ} (h : off + r ≤ s) {i : Fin s} (hi : i.val < off)
    (j : Fin r) : (⟨j.val + off, by omega⟩ : Fin s) ≠ i := by
  intro heq
  have : j.val + off = i.val := congrArg Fin.val heq
  omega

/-- Register renaming preserves `Code.IsRandFree`. -/
theorem code_isRandFree_rename {B : Basis} {r r' : ℕ} (f : Fin r → Fin r') (c : Code B r) :
    (c.rename f).IsRandFree ↔ c.IsRandFree := by
  induction c with
  | op _ => simp [Code.rename, Code.IsRandFree]
  | seq _ _ ih₁ ih₂ => simp [Code.rename, Code.IsRandFree, ih₁, ih₂]
  | branch _ _ _ ih₁ ih₂ => simp [Code.rename, Code.IsRandFree, ih₁, ih₂]
  | loop _ _ ih => simp [Code.rename, Code.IsRandFree, ih]
  | rand _ _ => simp [Code.rename, Code.IsRandFree]

/-- Register renaming preserves `Code.ReadsWidth`. -/
theorem code_readsWidth_rename {B : Basis} {r r' : ℕ} (f : Fin r → Fin r') (c : Code B r) :
    (c.rename f).ReadsWidth ↔ c.ReadsWidth := by
  induction c with
  | op o =>
    cases o with
    | const _ _ => simp [Code.rename, Op.rename, Code.ReadsWidth, Op.ReadsWidth]
    | copy _ _ => simp [Code.rename, Op.rename, Code.ReadsWidth, Op.ReadsWidth]
    | load _ _ => simp [Code.rename, Op.rename, Code.ReadsWidth, Op.ReadsWidth]
    | store _ _ => simp [Code.rename, Op.rename, Code.ReadsWidth, Op.ReadsWidth]
    | alu _ _ _ => simp [Code.rename, Op.rename, Code.ReadsWidth, Op.ReadsWidth]
  | seq _ _ ih₁ ih₂ => simp [Code.rename, Code.ReadsWidth, ih₁, ih₂]
  | branch _ _ _ ih₁ ih₂ => simp [Code.rename, Code.ReadsWidth, ih₁, ih₂]
  | loop _ _ ih => simp [Code.rename, Code.ReadsWidth, ih]
  | rand _ _ => simp [Code.rename, Code.ReadsWidth]

/-! ### 1. Conjecture 8 (`$k$-clique` conjecture) and canonical answer encoding -/

/-- **Conjecture 8** (`main.tex:343-345`): no combinatorial (`C`-class) algorithm solves
`$k$-clique` on `n` vertices in time `O(n^{k - ε})` for any `ε > 0`.

Parameterized over `C : WordRAMClass` so the conjecture cleanly models combinatorial Word-RAM
algorithms without being falsely refuted by fast matrix multiplication. -/
@[expose] def KCliqueConjecture (C : WordRAMClass) : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (ε : ℝ), 0 < ε →
      ∀ (K : ℝ), 0 < K →
        ∀ (time : GraphInput → ℕ)
          (dec : WordRAMDecider (HasKClique k) GraphInput.enc time),
          C dec.code →
          ¬(∀ G : GraphInput, (time G : ℝ) ≤ K * ((G.dim : ℝ) + 1) ^ ((k : ℝ) - ε))

/-- Canonical 1-word Word-RAM encoding of a Boolean decision answer (`[0]` or `[1]`). -/
@[expose] def encBool1 (b : Bool) : List ℕ :=
  [b.toNat]

/-- Explicit singleton form of `encBool1 b`. -/
theorem encBool1_eq (b : Bool) : encBool1 b = [b.toNat] := rfl

@[simp]
theorem encBool1_length (b : Bool) : (encBool1 b).length = 1 := rfl

theorem encBool1_injective : Function.Injective encBool1 := by
  intro a b h
  cases a <;> cases b <;> simp [encBool1] at h ⊢

/-! ### 2. Combinatorial helpers for `cliqueM`, base-`n` tuple enumeration, and cliques -/

theorem cliqueM_eq_range' (n : ℕ) : cliqueM n = List.range' 1 n := by
  apply List.ext_getElem
  · simp [cliqueM_eq_map]
  · intro i hi₁ hi₂
    simp [cliqueM_eq_map, Nat.add_comm]

theorem cliqueM_take_eq_range' {n u : ℕ} (hu : u ≤ n) :
    (cliqueM n).take u = List.range' 1 u := by
  apply List.ext_getElem
  · simp [cliqueM_eq_map, hu]
  · intro i hi₁ hi₂
    simp [cliqueM_eq_map, Nat.add_comm]

theorem cliqueM_drop_eq_range' (n u : ℕ) :
    (cliqueM n).drop u = List.range' (u + 1) (n - u) := by
  apply List.ext_getElem
  · simp [cliqueM_eq_map]
  · intro i hi₁ hi₂
    simp [cliqueM_eq_map]
    omega

/-- Base-`n` digits of `iter` of length `r`: `j ↦ (iter / n^j) % n`. -/
@[expose] def tupleOfIter (n r iter : ℕ) : List ℕ :=
  (List.range r).map fun j ↦ (iter / n ^ j) % n

/-- Explicit mapped-range form of `tupleOfIter n r iter`. -/
theorem tupleOfIter_eq (n r iter : ℕ) :
    tupleOfIter n r iter = (List.range r).map fun j ↦ (iter / n ^ j) % n := rfl

@[simp]
theorem tupleOfIter_length (n r iter : ℕ) : (tupleOfIter n r iter).length = r := by
  simp [tupleOfIter]

theorem tupleOfIter_lt {n : ℕ} (hn : 0 < n) (r iter : ℕ) :
    ∀ x ∈ tupleOfIter n r iter, x < n := by
  intro x hx
  simp only [tupleOfIter, List.mem_map, List.mem_range] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact Nat.mod_lt _ hn

/-- Every `r`-tuple `S : List (Fin n)` appears as `tupleOfIter n r iter` for some `iter < n^r`. -/
theorem tupleOfIter_surj {n : ℕ} (S : List (Fin n)) :
    ∃ iter < n ^ S.length, tupleOfIter n S.length iter = S.map Fin.val := by
  induction S with
  | nil => exact ⟨0, by simp, by simp [tupleOfIter]⟩
  | cons a rest ih =>
    obtain ⟨iter', hlt', heq'⟩ := ih
    refine ⟨a.val + n * iter', ?_, ?_⟩
    · simp only [List.length_cons, pow_succ']
      have h1 : n * (iter' + 1) ≤ n * n ^ rest.length := Nat.mul_le_mul_left n hlt'
      have h2 : n * (iter' + 1) = n * iter' + n := by ring
      omega
    · apply List.ext_getElem
      · simp [tupleOfIter]
      · intro j hj₁ hj₂
        simp only [tupleOfIter, List.getElem_map, List.getElem_range] at hj₁ ⊢
        cases j with
        | zero =>
          simp only [pow_zero, Nat.div_one, List.getElem_cons_zero]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
        | succ j' =>
          have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
          have hdiv : (a.val + n * iter') / n ^ (j' + 1) = iter' / n ^ j' := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
              Nat.div_eq_of_lt a.isLt, Nat.zero_add]
          rw [hdiv]
          have hget := congrArg (fun l : List ℕ ↦ l[j']?) heq'
          have hj'_lt : j' < rest.length := by simp at hj₂; omega
          rw [List.getElem?_eq_getElem (by simp [tupleOfIter, hj'_lt]),
            List.getElem?_eq_getElem (by simp [hj'_lt])] at hget
          have hval := Option.some.inj hget
          simpa [tupleOfIter] using hval

private theorem list_nodup_of_toFinset_card {α : Type*} [DecidableEq α] :
    ∀ L : List α, L.toFinset.card = L.length → L.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    have hnot : a ∉ rest := by
      intro hmem
      have h1 : (a :: rest).toFinset = rest.toFinset := by
        simp [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hmem)]
      rw [h1] at h
      have hle := List.toFinset_card_le rest
      simp only [List.length_cons] at h
      omega
    have hnot' : a ∉ rest.toFinset := by simpa [List.mem_toFinset] using hnot
    have hcard : rest.toFinset.card = rest.length := by
      simp only [List.toFinset_cons, Finset.card_insert_of_notMem hnot', List.length_cons] at h
      omega
    exact List.nodup_cons.mpr ⟨hnot, list_nodup_of_toFinset_card rest hcard⟩

/-- Exact equivalence between pairwise upper-triangular adjacency on a length-`r` list `S` and
`G.toSimpleGraph.IsNClique r S.toFinset`. -/
theorem pairwise_adj_iff_isNClique {G : GraphInput} {r : ℕ} (S : List (Fin G.dim))
    (hlen : S.length = r) :
    (∀ (a b : ℕ) (ha : a < S.length) (hb : b < S.length),
      a < b → G.toSimpleGraph.Adj (S[a]'ha) (S[b]'hb)) ↔
      G.toSimpleGraph.IsNClique r S.toFinset := by
  constructor
  · intro hadj
    have hnd : S.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      dsimp only at hab
      rcases lt_trichotomy a b with h | h | h
      · exfalso
        have h1 := hadj a b ha hb h
        rw [hab] at h1
        exact G.toSimpleGraph.loopless.irrefl _ h1
      · exact Fin.ext h
      · exfalso
        have h1 := hadj b a hb ha h
        rw [← hab] at h1
        exact G.toSimpleGraph.loopless.irrefl _ h1
    refine ⟨?_, by rw [List.toFinset_card_of_nodup hnd, hlen]⟩
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    rcases lt_trichotomy a b with h | h | h
    · exact hadj a b ha hb h
    · subst h; exact absurd rfl huv
    · exact (hadj b a hb ha h).symm
  · intro hcl a b ha hb hab
    have hcard : S.toFinset.card = S.length := by rw [hcl.card_eq, hlen]
    have hnd : S.Nodup := list_nodup_of_toFinset_card S hcard
    have hne : S[a]'ha ≠ S[b]'hb := fun heq ↦ by
      have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
      have : a = b := congrArg Fin.val hinj
      omega
    exact hcl.isClique (List.mem_toFinset.mpr (List.getElem_mem ha))
      (List.mem_toFinset.mpr (List.getElem_mem hb)) hne

/-- `HasKClique k G` iff there exists a length-`k` list of vertices whose upper-triangular pairs
are adjacent in `G`. -/
theorem hasKClique_iff_exists_tuple {k : ℕ} {G : GraphInput} :
    HasKClique k G ↔
      ∃ S : List (Fin G.dim), S.length = k ∧
        ∀ (a b : ℕ) (ha : a < S.length) (hb : b < S.length),
          a < b → G.toSimpleGraph.Adj (S[a]'ha) (S[b]'hb) := by
  constructor
  · rintro ⟨T, hcl⟩
    refine ⟨T.toList, by rw [Finset.length_toList, hcl.card_eq], ?_⟩
    rw [pairwise_adj_iff_isNClique T.toList (by rw [Finset.length_toList, hcl.card_eq])]
    simpa using hcl
  · rintro ⟨S, hlen, hadj⟩
    exact ⟨S.toFinset, (pairwise_adj_iff_isNClique S hlen).mp hadj⟩

/-! ### 3. Word-RAM primitives: `writeZerosCode`, `writeIncRangeCode`, `powCode`, `intRootCode` -/

/-- Prefix-write frame step used across sequential writer loops. -/
theorem prefix_step {m m₀ : ℕ → ℕ} {base k : ℕ} {e : ℕ → ℕ}
    (hwr : ∀ t < k, m (base + t) = e t)
    (hfr : ∀ a, ¬(base ≤ a ∧ a < base + k) → m a = m₀ a) :
    (∀ t < k + 1, Function.update m (base + k) (e k) (base + t) = e t) ∧
    (∀ a, ¬(base ≤ a ∧ a < base + (k + 1)) →
      Function.update m (base + k) (e k) a = m₀ a) := by
  refine ⟨fun t ht ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases htk : t = k
    · subst htk; exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]; exact hwr t (by omega)
  · rw [Function.update_of_ne (by omega)]; exact hfr a (by omega)

/-- `writeZerosCode`: writes `r1` zeros starting at `r0`, advancing `r0` to `r0 + r1` (4 regs).
- `r0 = cur`, `r1 = count`, `r2 = i`, `r3 = tmp`. -/
def writeZerosCode : Code .standard 4 :=
  .seq (.op (.const 2 0))
    (.loop (.lt 2 1)
      (.seq (.op (.const 3 0))
        (.seq (.op (.store 0 3))
          (.seq (.op (.const 3 1))
            (.seq (.op (.bin .add 0 0 3))
                  (.op (.bin .add 2 2 3)))))))

theorem writeZerosCode_isRandFree : writeZerosCode.IsRandFree := by decide

theorem writeZerosCode_noWidth : ¬writeZerosCode.ReadsWidth := by decide

theorem writeZerosCode_exec {w cur count : ℕ} {x : Data 4}
    (hr0 : x.regs 0 = cur) (hr1 : x.regs 1 = count)
    (hfit : Fits w (cur + count + 1)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w writeZerosCode x y (count * 7 + 3) ∧
      y.regs 0 = cur + count ∧
      y.regs 1 = count ∧
      MemHolds y.mem cur (List.replicate count 0) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + count) → y.mem a = x.mem a) := by
  apply WP.exists_execWithin
  unfold writeZerosCode
  wram_exec [hr0, hr1]
  apply wp_loop_count (N := count) (T := 5)
    (fun k z ↦ z.regs 0 = cur + k ∧ z.regs 1 = count ∧
      (∀ t < k, z.mem (cur + t) = 0) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + k) → z.mem a = x.mem a))
  · exact fun z hz ↦ hz.2.1
  · intro z hz hlt
    obtain ⟨hz0, hz1, hwr, hfr⟩ := hz
    set k := z.regs 2
    have hfit_c1 : Fits w (cur + k + 1) := hfit.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
    have hfit0 : Fits w 0 := fits_zero w
    wram_exec [hz0, hz1]
    refine ⟨⟨by wram_simp; omega, by wram_simp [hz1], ?_⟩, by wram_simp; rfl⟩
    have hst := prefix_step hwr hfr (e := fun _ ↦ 0)
    simpa using hst
  · wram_simp; exact Nat.zero_le _
  · exact ⟨by wram_simp [hr0], by wram_simp [hr1],
      fun t ht ↦ by wram_simp at ht, fun _ _ ↦ rfl⟩
  · intro y ⟨hy0, hy1, hwr, hfr⟩ _
    refine ⟨by wram_simp; omega, hy0, hy1, ?_, hfr⟩
    intro t ht
    simp only [List.length_replicate] at ht
    simp [hwr t ht]

/-- `writeIncRangeCode`: writes `[r1, r1 + 1, ..., r1 + r2 - 1]` (`List.range' startVal count`)
starting at `r0`, advancing `r0` to `r0 + r2` (6 regs).
- `r0 = cur`, `r1 = startVal`, `r2 = count`, `r3 = i`, `r4 = val`, `r5 = tmp`. -/
def writeIncRangeCode : Code .standard 6 :=
  .seq (.op (.const 3 0))
    (.seq (.op (.copy 4 1))
      (.loop (.lt 3 2)
        (.seq (.op (.store 0 4))
          (.seq (.op (.const 5 1))
            (.seq (.op (.bin .add 0 0 5))
              (.seq (.op (.bin .add 4 4 5))
                    (.op (.bin .add 3 3 5))))))))

theorem writeIncRangeCode_isRandFree : writeIncRangeCode.IsRandFree := by decide

theorem writeIncRangeCode_noWidth : ¬writeIncRangeCode.ReadsWidth := by decide

theorem writeIncRangeCode_exec {w cur startVal count : ℕ} {x : Data 6}
    (hr0 : x.regs 0 = cur) (hr1 : x.regs 1 = startVal) (hr2 : x.regs 2 = count)
    (hfit : Fits w (max (cur + count) (startVal + count) + 1)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w writeIncRangeCode x y (count * 7 + 4) ∧
      y.regs 0 = cur + count ∧
      y.regs 1 = startVal ∧
      y.regs 2 = count ∧
      MemHolds y.mem cur (List.range' startVal count) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + count) → y.mem a = x.mem a) := by
  have hfit_cur : Fits w (cur + count + 1) :=
    hfit.of_le (by have := le_max_left (cur + count) (startVal + count); omega)
  have hfit_val : Fits w (startVal + count + 1) :=
    hfit.of_le (by have := le_max_right (cur + count) (startVal + count); omega)
  apply WP.exists_execWithin
  unfold writeIncRangeCode
  wram_exec [hr0, hr1, hr2]
  apply wp_loop_count (N := count) (T := 5)
    (fun k z ↦ z.regs 0 = cur + k ∧ z.regs 1 = startVal ∧ z.regs 2 = count ∧
      z.regs 4 = startVal + k ∧
      (∀ t < k, z.mem (cur + t) = startVal + t) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + k) → z.mem a = x.mem a))
  · exact fun z hz ↦ hz.2.2.1
  · intro z hz hlt
    obtain ⟨hz0, hz1, hz2, hz4, hwr, hfr⟩ := hz
    set k := z.regs 3
    have hfc : Fits w (cur + k + 1) := hfit_cur.of_le (by omega)
    have hfv : Fits w (startVal + k + 1) := hfit_val.of_le (by omega)
    have hfk : Fits w (k + 1) := hfit_cur.of_le (by omega)
    wram_exec [hz0, hz1, hz2, hz4]
    refine ⟨⟨by wram_simp; omega, by wram_simp [hz1], by wram_simp [hz2],
      by wram_simp; omega, ?_⟩, by wram_simp; rfl⟩
    have hst := prefix_step hwr hfr (e := fun t ↦ startVal + t)
    simpa using hst
  · wram_simp; exact Nat.zero_le _
  · exact ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp [hr2],
      by wram_simp, fun t ht ↦ by wram_simp at ht, fun _ _ ↦ rfl⟩
  · intro y ⟨hy0, hy1, hy2, _, hwr, hfr⟩ _
    refine ⟨by wram_simp; omega, hy0, hy1, hy2, ?_, hfr⟩
    intro t ht
    simp only [List.length_range'] at ht
    simp [hwr t ht]

/-- `powCode`: computes `r2 = r0 ^ r1` without modifying memory (5 regs).
- `r0 = base`, `r1 = exp`, `r2 = acc`, `r3 = i`, `r4 = one`. -/
def powCode : Code .standard 5 :=
  .seq (.op (.const 2 1))
    (.seq (.op (.const 3 0))
      (.seq (.op (.const 4 1))
        (.loop (.lt 3 1)
          (.seq (.op (.bin .mul 2 2 0))
                (.op (.bin .add 3 3 4))))))

theorem powCode_isRandFree : powCode.IsRandFree := by decide

theorem powCode_noWidth : ¬powCode.ReadsWidth := by decide

theorem powCode_exec {w base exp : ℕ} {x : Data 5}
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = exp)
    (hfit : Fits w (max (base ^ exp) exp + 1)) :
    ∃ y, ExecWithin w powCode x y (exp * 4 + 5) ∧
      y.regs 0 = base ∧ y.regs 1 = exp ∧ y.regs 2 = base ^ exp ∧
      y.mem = x.mem := by
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_exp : Fits w (exp + 1) := hfit.of_le (by have := le_max_right (base ^ exp) exp; omega)
  have hfit_pow : Fits w (base ^ exp + 1) :=
    hfit.of_le (by have := le_max_left (base ^ exp) exp; omega)
  apply WP.exists_execWithin
  unfold powCode
  wram_exec [hr0, hr1]
  apply wp_loop_count (N := exp) (T := 2)
    (fun k z ↦ z.regs 0 = base ∧ z.regs 1 = exp ∧ z.regs 2 = base ^ k ∧
      z.regs 4 = 1 ∧ z.mem = x.mem)
  · exact fun z hz ↦ hz.2.1
  · intro z hz hlt
    obtain ⟨hz0, hz1, hz2, hz4, hzmem⟩ := hz
    set k := z.regs 3
    have hpow_le : base ^ k * base ≤ base ^ exp := by
      rw [← pow_succ]
      cases base with
      | zero => simp
      | succ b => exact Nat.pow_le_pow_right (Nat.succ_pos b) hlt
    have hfp : Fits w (base ^ k * base) := hfit_pow.of_le (by omega)
    have hfk : Fits w (k + 1) := hfit_exp.of_le (by omega)
    wram_exec [hz0, hz1, hz2, hz4]
    exact ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp; rw [pow_succ],
      by wram_simp [hz4], hzmem⟩, by wram_simp; rfl⟩
  · wram_simp; exact Nat.zero_le _
  · exact ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp; simp, by wram_simp, rfl⟩
  · intro y ⟨hy0, hy1, hy2, _, hymem⟩ _
    exact ⟨by wram_simp; omega, hy0, hy1, hy2, hymem⟩

/-- Register map embedding `powCode` into registers `5..9` of `intRootCode`. -/
private def intRootPowMap : Fin 5 → Fin 10 :=
  fun i ↦ ⟨i.val + 5, by omega⟩

private theorem intRootPowMap_inj : Function.Injective intRootPowMap := by
  intro a b h; exact Fin.ext (by simpa [intRootPowMap] using congrArg Fin.val h)

/-- `intRootCode`: given `r0 = n`, `r1 = q` (`1 ≤ q`), computes `r2 = max 1 ⌊n^{1/q}⌋` in
`O(q * (n + 1))` instructions without modifying memory (10 regs).
- `r0 = n`, `r1 = q`, `r2 = g`, `r3 = step`, `r4 = lim (n + 1)`, `r5..r9 = powCode bank`. -/
def intRootCode : Code .standard 10 :=
  .seq (.op (.const 2 1))
    (.seq (.op (.const 3 0))
      (.seq (.op (.const 5 1))
        (.seq (.op (.bin .add 4 0 5))
          (.loop (.lt 3 4)
            (.seq (.op (.const 5 1))
              (.seq (.op (.bin .add 5 2 5))
                (.seq (.op (.copy 6 1))
                  (.seq (powCode.rename intRootPowMap)
                    (.seq (.branch (.lt 0 7)
                            (.op (.copy 2 2))
                            (.seq (.op (.const 5 1)) (.op (.bin .add 2 2 5))))
                      (.seq (.op (.const 5 1))
                            (.op (.bin .add 3 3 5))))))))))))

theorem intRootCode_isRandFree : intRootCode.IsRandFree := by decide

theorem intRootCode_noWidth : ¬intRootCode.ReadsWidth := by decide

theorem intRootCode_exec {w n q : ℕ} (hq : 1 ≤ q) {x : Data 10}
    (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = q)
    (hfit : Fits w (max ((n + 2) ^ q) (max n q) + 2)) :
    ∃ y, ExecWithin w intRootCode x y ((n + 1) * (q * 4 + 16) + 6) ∧
      y.regs 0 = n ∧ y.regs 1 = q ∧
      1 ≤ y.regs 2 ∧ y.regs 2 ≤ max 1 n ∧
      (y.regs 2) ^ q ≤ max 1 n ∧ n < (y.regs 2 + 1) ^ q ∧
      y.mem = x.mem := by
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_n1 : Fits w (n + 1) := by
    have h1 := le_max_right ((n + 2) ^ q) (max n q)
    have h2 := le_max_left n q
    exact hfit.of_le (by omega)
  have hfit_q1 : Fits w (q + 1) := by
    have h1 := le_max_right ((n + 2) ^ q) (max n q)
    have h2 := le_max_right n q
    exact hfit.of_le (by omega)
  have hfit_pow : Fits w ((n + 2) ^ q + 1) :=
    hfit.of_le (by have := le_max_left ((n + 2) ^ q) (max n q); omega)
  apply WP.exists_execWithin
  unfold intRootCode
  wram_exec [hr0, hr1]
  apply wp_loop_count (N := n + 1) (T := q * 4 + 14)
    (fun k z ↦ z.regs 0 = n ∧ z.regs 1 = q ∧ z.regs 4 = n + 1 ∧
      1 ≤ z.regs 2 ∧ z.regs 2 ≤ k + 1 ∧ (z.regs 2) ^ q ≤ max 1 n ∧
      (z.regs 2 < k + 1 → n < (z.regs 2 + 1) ^ q) ∧ z.mem = x.mem)
  · exact fun z hz ↦ hz.2.2.1
  · intro z hz hlt
    obtain ⟨hz0, hz1, hz4, hg1, hgle, hgpow, hdone, hzmem⟩ := hz
    set k := z.regs 3
    set g := z.regs 2
    have hg_le_n1 : g ≤ n + 1 := by
      have h1 : g ≤ g ^ q := Nat.le_self_pow (by omega : q ≠ 0) g
      have h2 : max 1 n ≤ n + 1 := max_le (by omega) (by omega)
      exact le_trans h1 (le_trans hgpow h2)
    have hfit_g1 : Fits w (g + 1) := by
      have h1 : g + 1 ≤ n + 2 := by omega
      have h2 : n + 2 ≤ (n + 2) ^ q := Nat.le_self_pow (by omega : q ≠ 0) (n + 2)
      exact hfit_pow.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hfit_n1.of_le (by omega)
    wram_exec [hz0, hz1, hz4]
    apply WP.name; intro z1 hz1'
    have hgpow_fit : Fits w (max ((g + 1) ^ q) q + 1) := by
      have hp : (g + 1) ^ q ≤ (n + 2) ^ q := Nat.pow_le_pow_left (by omega) q
      exact hfit.of_le (by
        have := le_max_left ((n + 2) ^ q) (max n q)
        have := le_max_right ((n + 2) ^ q) (max n q)
        have := le_max_right n q
        omega)
    obtain ⟨z2, hz2_exec, hz2_post, hz2_fr⟩ :=
      ExecWithin.rename_post intRootPowMap_inj
        (powCode_exec (w := w) (base := g + 1) (exp := q) (x := z1.comap intRootPowMap)
          (by rw [Data.comap_regs, hz1']; wram_simp; rfl)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          hgpow_fit)
    obtain ⟨_, _, hz2_pow, hz2_mem⟩ := hz2_post
    have hz2_0 : z2.regs 0 = n := by
      rw [hz2_fr 0 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz0]
    have hz2_1 : z2.regs 1 = q := by
      rw [hz2_fr 1 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz1]
    have hz2_2 : z2.regs 2 = g := by
      rw [hz2_fr 2 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp; rfl
    have hz2_3 : z2.regs 3 = k := by
      rw [hz2_fr 3 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp; rfl
    have hz2_4 : z2.regs 4 = n + 1 := by
      rw [hz2_fr 4 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz4]
    have hz2_7 : z2.regs 7 = (g + 1) ^ q := by simpa [intRootPowMap] using hz2_pow
    have hz2_mem' : z2.mem = x.mem := by
      have hm1 : z1.mem = z.mem := by rw [hz1']; rfl
      have hm2 : z2.mem = z1.mem := by simpa [Data.comap_mem] using hz2_mem
      rw [hm2, hm1, hzmem]
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz2_7]
    · -- `n < (g + 1) ^ q`: keep `g`
      refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_4],
        by wram_simp [hz2_2]; omega, by wram_simp [hz2_2]; omega,
        by wram_simp [hz2_2]; exact hgpow,
        fun _ ↦ by wram_simp [hz2_2]; omega, hz2_mem'⟩, by wram_simp [hz2_3]⟩
    · -- `(g + 1) ^ q ≤ n`: increment `g` to `g + 1`
      have hle_n : (g + 1) ^ q ≤ n := by omega
      refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_4],
        by wram_simp, by wram_simp; omega,
        by wram_simp; exact le_trans hle_n (le_max_right 1 n),
        fun hlt' ↦ by
          exfalso
          have hlt'' : g < k + 1 := by wram_simp at hlt'; omega
          have := hdone hlt''
          omega,
        hz2_mem'⟩, by wram_simp [hz2_3]⟩
  · wram_simp
  · exact ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp; simp, fun h ↦ by wram_simp at h, rfl⟩
  · intro y ⟨hy0, hy1, _, hg1, _, hgpow, hdone, hymem⟩ _
    have hg_lt : y.regs 2 < n + 2 := by
      by_contra hge
      have h1 : n + 2 ≤ y.regs 2 := by omega
      have h2 : n + 2 ≤ (y.regs 2) ^ q :=
        le_trans h1 (Nat.le_self_pow (by omega : q ≠ 0) (y.regs 2))
      omega
    have hg_le_max : y.regs 2 ≤ max 1 n := by
      have h1 : y.regs 2 ≤ (y.regs 2) ^ q := Nat.le_self_pow (by omega : q ≠ 0) (y.regs 2)
      omega
    refine ⟨?_, hy0, hy1, hg1, hg_le_max, hgpow, hdone hg_lt, hymem⟩
    wram_simp
    have hqeq : q * 4 + 14 + 2 = q * 4 + 16 := by omega
    rw [hqeq]

/-! ### 4. Base-`n` tuple unpacker and `O(r^2)` clique checker -/

/-- `unpackTupleCode`: writes `tupleOfIter r0 r1 r3` into `[r2, r2 + r3)` (8 regs).
- `r0 = iter`, `r1 = n` (`0 < n`), `r2 = tupleBase`, `r3 = r`,
  `r4 = cur`, `r5 = j`, `r6 = digit`, `r7 = tmp`. -/
def unpackTupleCode : Code .standard 8 :=
  .seq (.op (.copy 4 0))
    (.seq (.op (.const 5 0))
      (.loop (.lt 5 3)
        (.seq (.op (.bin .mod 6 4 1))
          (.seq (.op (.bin .add 7 2 5))
            (.seq (.op (.store 7 6))
              (.seq (.op (.bin .div 4 4 1))
                (.seq (.op (.const 7 1))
                      (.op (.bin .add 5 5 7)))))))))

theorem unpackTupleCode_isRandFree : unpackTupleCode.IsRandFree := by decide

theorem unpackTupleCode_noWidth : ¬unpackTupleCode.ReadsWidth := by decide

theorem unpackTupleCode_exec {w iter n tupleBase r : ℕ} (hn : 0 < n) {x : Data 8}
    (hr0 : x.regs 0 = iter) (hr1 : x.regs 1 = n)
    (hr2 : x.regs 2 = tupleBase) (hr3 : x.regs 3 = r)
    (hfit : Fits w (max iter (max n (tupleBase + r)) + 1)) :
    ∃ y, ExecWithin w unpackTupleCode x y (r * 8 + 4) ∧
      MemHolds y.mem tupleBase (tupleOfIter n r iter) ∧
      (∀ a, ¬(tupleBase ≤ a ∧ a < tupleBase + r) → y.mem a = x.mem a) := by
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_iter : Fits w (iter + 1) :=
    hfit.of_le (by have := le_max_left iter (max n (tupleBase + r)); omega)
  have hfit_n : Fits w (n + 1) := by
    have := le_max_right iter (max n (tupleBase + r))
    have := le_max_left n (tupleBase + r)
    exact hfit.of_le (by omega)
  have hfit_tb : Fits w (tupleBase + r + 1) := by
    have := le_max_right iter (max n (tupleBase + r))
    have := le_max_right n (tupleBase + r)
    exact hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold unpackTupleCode
  wram_exec [hr0, hr1, hr2, hr3]
  apply wp_loop_count (N := r) (T := 6)
    (fun k z ↦ z.regs 1 = n ∧ z.regs 2 = tupleBase ∧ z.regs 3 = r ∧
      z.regs 4 = iter / n ^ k ∧
      (∀ t < k, z.mem (tupleBase + t) = (iter / n ^ t) % n) ∧
      (∀ a, ¬(tupleBase ≤ a ∧ a < tupleBase + k) → z.mem a = x.mem a))
  · exact fun z hz ↦ hz.2.2.1
  · intro z hz hlt
    obtain ⟨hz1, hz2, hz3, hz4, hwr, hfr⟩ := hz
    set k := z.regs 5
    have hfit_mod : Fits w ((iter / n ^ k) % n) :=
      hfit_n.of_le (le_of_lt (Nat.lt_succ_of_lt (Nat.mod_lt _ hn)))
    have hfit_addr : Fits w (tupleBase + k) := hfit_tb.of_le (by omega)
    have hfit_div : Fits w (iter / n ^ k / n) :=
      hfit_iter.of_le (le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) (by omega)))
    have hfit_k1 : Fits w (k + 1) := hfit_tb.of_le (by omega)
    wram_exec [hz1, hz2, hz3, hz4]
    refine ⟨⟨by wram_simp [hz1], by wram_simp [hz2], by wram_simp [hz3], ?_, ?_⟩,
      by wram_simp; rfl⟩
    · wram_simp
      rw [Nat.div_div_eq_div_mul, pow_succ]
    · have hst := prefix_step hwr hfr (e := fun t ↦ (iter / n ^ t) % n)
      simpa using hst
  · wram_simp; exact Nat.zero_le _
  · exact ⟨by wram_simp [hr1], by wram_simp [hr2], by wram_simp [hr3],
      by wram_simp; simp, fun t ht ↦ by wram_simp at ht, fun _ _ ↦ rfl⟩
  · intro y ⟨_, _, _, _, hwr, hfr⟩ _
    refine ⟨by wram_simp; omega, ?_, hfr⟩
    intro t ht
    simp only [tupleOfIter_length] at ht
    simp [tupleOfIter, hwr t ht]

/-- `checkTupleCliqueCode`: checks if the `r`-tuple `S` at `[r2, r2 + r)` is pairwise adjacent
in `G` (encoded at `r0` with `r1 = G.dim`), setting `r4 = 1` iff true (`0` otherwise), modifying
ZERO memory (10 regs).
- `r0 = inBase`, `r1 = n`, `r2 = tupleBase`, `r3 = r`, `r4 = ok`,
  `r5 = a`, `r6 = b`, `r7 = u/addr`, `r8 = v/val`, `r9 = tmp/const`. -/
def checkTupleCliqueCode : Code .standard 10 :=
  .seq (.op (.const 4 1))
    (.seq (.op (.const 5 0))
      (.loop (.lt 5 3)
        (.seq (.op (.const 9 1))
          (.seq (.op (.bin .add 6 5 9))
            (.seq (.loop (.lt 6 3)
                    (.seq (.op (.bin .add 7 2 5))
                      (.seq (.op (.load 7 7))
                        (.seq (.op (.bin .add 8 2 6))
                          (.seq (.op (.load 8 8))
                            (.seq (.op (.bin .mul 7 7 1))
                              (.seq (.op (.bin .add 7 7 8))
                                (.seq (.op (.bin .add 7 7 0))
                                  (.seq (.op (.const 9 1))
                                    (.seq (.op (.bin .add 7 7 9))
                                      (.seq (.op (.load 8 7))
                                        (.seq (.op (.const 9 0))
                                          (.seq (.branch (.eq 8 9)
                                                  (.op (.const 4 0))
                                                  (.op (.copy 4 4)))
                                            (.seq (.op (.const 9 1))
                                                  (.op (.bin .add 6 6 9))))))))))))))))
              (.seq (.op (.const 9 1))
                    (.op (.bin .add 5 5 9))))))))

theorem checkTupleCliqueCode_isRandFree : checkTupleCliqueCode.IsRandFree := by decide

theorem checkTupleCliqueCode_noWidth : ¬checkTupleCliqueCode.ReadsWidth := by decide

theorem checkTupleCliqueCode_exec (G : GraphInput) (S : List (Fin G.dim))
    {w inBase tupleBase : ℕ} {x : Data 10}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = G.dim)
    (hr2 : x.regs 2 = tupleBase) (hr3 : x.regs 3 = S.length)
    (hG : MemHolds x.mem inBase G.enc)
    (hS : MemHolds x.mem tupleBase (S.map Fin.val))
    (hfit : Fits w (max (inBase + G.enc.length) (tupleBase + S.length) + 2)) :
    ∃ y, ExecWithin w checkTupleCliqueCode x y (S.length * (S.length * 19 + 8) + 4) ∧
      y.regs 4 ≤ 1 ∧
      (y.regs 4 = 1 ↔ G.toSimpleGraph.IsNClique S.length S.toFinset) ∧
      y.mem = x.mem := by
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_in : Fits w (inBase + G.enc.length + 1) :=
    hfit.of_le (by have := le_max_left (inBase + G.enc.length) (tupleBase + S.length); omega)
  have hfit_tb : Fits w (tupleBase + S.length + 1) :=
    hfit.of_le (by have := le_max_right (inBase + G.enc.length) (tupleBase + S.length); omega)
  apply WP.exists_execWithin
  unfold checkTupleCliqueCode
  wram_exec [hr0, hr1, hr2, hr3]
  apply wp_loop_count (N := S.length) (T := S.length * 19 + 6)
    (fun a z ↦ z.regs 0 = inBase ∧ z.regs 1 = G.dim ∧ z.regs 2 = tupleBase ∧ z.regs 3 = S.length ∧
      z.regs 4 ≤ 1 ∧
      (z.regs 4 = 1 ↔ ∀ (a' b' : ℕ) (ha' : a' < S.length) (hb' : b' < S.length),
        a' < a → a' < b' → G.toSimpleGraph.Adj (S[a']'ha') (S[b']'hb')) ∧
      z.mem = x.mem)
  · exact fun z hz ↦ hz.2.2.2.1
  · intro z hz halt
    obtain ⟨hz0, hz1, hz2, hz3, hz4le, hz4iff, hzmem⟩ := hz
    set a := z.regs 5
    have hfa1 : Fits w (a + 1) := hfit_tb.of_le (by omega)
    wram_exec [hz0, hz1, hz2, hz3]
    apply wp_loop_count (N := S.length) (T := 17)
      (fun b z' ↦ z'.regs 0 = inBase ∧ z'.regs 1 = G.dim ∧ z'.regs 2 = tupleBase ∧
        z'.regs 3 = S.length ∧ z'.regs 5 = a ∧ a < b ∧ z'.regs 4 ≤ 1 ∧
        (z'.regs 4 = 1 ↔
          (∀ (a' b' : ℕ) (ha' : a' < S.length) (hb' : b' < S.length),
            a' < a → a' < b' → G.toSimpleGraph.Adj (S[a']'ha') (S[b']'hb')) ∧
          (∀ (b' : ℕ) (hb' : b' < S.length),
            a < b' → b' < b → G.toSimpleGraph.Adj (S[a]'halt) (S[b']'hb'))) ∧
        z'.mem = x.mem)
    · exact fun z' hz' ↦ hz'.2.2.2.1
    · intro z' hz' hblt
      obtain ⟨hz'0, hz'1, hz'2, hz'3, hz'5, hab, hz'4le, hz'4iff, hz'mem⟩ := hz'
      set b := z'.regs 6
      have hSa : z'.mem (tupleBase + a) = (S[a]'halt).val := by
        have h := hS a (by simp; omega)
        rw [hz'mem]; simpa using h
      have hSb : z'.mem (tupleBase + b) = (S[b]'hblt).val := by
        have h := hS b (by simp; omega)
        rw [hz'mem]; simpa using h
      have haddr_lt : 1 + (S[a]'halt).val * G.dim + (S[b]'hblt).val < G.enc.length := by
        rw [GraphInput.enc_length]
        have h1 : ((S[a]'halt).val + 1) * G.dim ≤ G.dim * G.dim :=
          Nat.mul_le_mul_right G.dim (S[a]'halt).isLt
        have h2 : ((S[a]'halt).val + 1) * G.dim = (S[a]'halt).val * G.dim + G.dim := by ring
        have h3 := (S[b]'hblt).isLt
        omega
      have hGval : z'.mem ((S[a]'halt).val * G.dim + (S[b]'hblt).val + inBase + 1) =
          (G.adj (S[a]'halt) (S[b]'hblt)).toNat := by
        have heq : (S[a]'halt).val * G.dim + (S[b]'hblt).val + inBase + 1 =
            inBase + (1 + (S[a]'halt).val * G.dim + (S[b]'hblt).val) := by omega
        rw [heq, hz'mem, hG _ haddr_lt]
        exact GraphInput.enc_getElem_entry G (S[a]'halt) (S[b]'hblt)
      have hfit_ta : Fits w (tupleBase + a) := hfit_tb.of_le (by omega)
      have hfit_tb' : Fits w (tupleBase + b) := hfit_tb.of_le (by omega)
      have hfit_mul : Fits w ((S[a]'halt).val * G.dim) := hfit_in.of_le (by omega)
      have hfit_add1 : Fits w ((S[a]'halt).val * G.dim + (S[b]'hblt).val) :=
        hfit_in.of_le (by omega)
      have hfit_add2 : Fits w ((S[a]'halt).val * G.dim + (S[b]'hblt).val + inBase) :=
        hfit_in.of_le (by omega)
      have hfit_add3 : Fits w ((S[a]'halt).val * G.dim + (S[b]'hblt).val + inBase + 1) :=
        hfit_in.of_le (by omega)
      have hfit_b1 : Fits w (b + 1) := hfit_tb.of_le (by omega)
      have hfit0 : Fits w 0 := fits_zero w
      wram_exec [hz'0, hz'1, hz'2, hz'3, hz'5, hSa, hSb, hGval]
      · -- `G.adj S[a] S[b] = false`: `ok := 0`
        have hfalse : ¬G.toSimpleGraph.Adj (S[a]'halt) (S[b]'hblt) := by
          intro hadj
          change G.adj (S[a]'halt) (S[b]'hblt) = true at hadj
          rw [show z'.regs 6 = b from rfl, hSb, hGval] at hc
          simp [hadj] at hc
        refine ⟨⟨by wram_simp [hz'0], by wram_simp [hz'1], by wram_simp [hz'2],
          by wram_simp [hz'3], by wram_simp [hz'5], by omega, by wram_simp, ?_, hz'mem⟩,
          by wram_simp; rfl⟩
        wram_simp
        constructor
        · exact False.elim
        · rintro ⟨_, h2⟩
          exact absurd (h2 b hblt hab (Nat.lt_succ_self b)) hfalse
      · -- `G.adj S[a] S[b] = true`: keep `ok`
        have htrue : G.toSimpleGraph.Adj (S[a]'halt) (S[b]'hblt) := by
          change G.adj (S[a]'halt) (S[b]'hblt) = true
          rw [show z'.regs 6 = b from rfl, hSb, hGval] at hc
          cases hval : G.adj (S[a]'halt) (S[b]'hblt) with
          | false => simp [hval] at hc
          | true => rfl
        refine ⟨⟨by wram_simp [hz'0], by wram_simp [hz'1], by wram_simp [hz'2],
          by wram_simp [hz'3], by wram_simp [hz'5], by omega,
          by wram_simp; exact hz'4le, ?_, hz'mem⟩, by wram_simp; rfl⟩
        wram_simp
        rw [hz'4iff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun b' hb' hab' hb'lt ↦ ?_⟩
          by_cases hbb' : b' = b
          · subst hbb'; exact htrue
          · exact h2 b' hb' hab' (by omega)
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun b' hb' hab' hb'lt ↦ h2 b' hb' hab' (by omega)⟩
    · wram_simp; omega
    · refine ⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2], by wram_simp [hz3],
        by wram_simp; rfl, by wram_simp; exact Nat.lt_succ_self a,
        by wram_simp; exact hz4le, ?_, hzmem⟩
      wram_simp; rw [hz4iff]
      exact ⟨fun h1 ↦ ⟨h1, fun b' _ hab' hb'lt ↦ by omega⟩, And.left⟩
    · intro z2 ⟨hz2_0, hz2_1, hz2_2, hz2_3, hz2_5, _, hz2_4le, hz2_4iff, hz2_mem⟩ _
      wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_5]
      refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
        by wram_simp [hz2_3], by wram_simp; exact hz2_4le, ?_, hz2_mem⟩, by wram_simp [hz2_5]⟩
      wram_simp
      rw [hz2_4iff]
      constructor
      · rintro ⟨h1, h2⟩ a' b' ha' hb' ha'lt hab'
        by_cases haa' : a' = a
        · subst haa'; exact h2 b' hb' hab' hb'
        · exact h1 a' b' ha' hb' (by omega) hab'
      · intro h
        exact ⟨fun a' b' ha' hb' ha'lt hab' ↦ h a' b' ha' hb' (by omega) hab',
          fun b' hb' hab' _ ↦ h a b' halt hb' (Nat.lt_succ_self a) hab'⟩
  · wram_simp; exact Nat.zero_le _
  · exact ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp [hr2], by wram_simp [hr3],
      by wram_simp, by wram_simp; simp, rfl⟩
  · intro y ⟨_, _, _, _, hy4le, hy4iff, hymem⟩ _
    refine ⟨by wram_simp; nlinarith only [Nat.zero_le S.length], hy4le, ?_, hymem⟩
    rw [hy4iff, ← pairwise_adj_iff_isNClique S rfl]
    exact ⟨fun h a b ha hb hab ↦ h a b ha hb ha hab, fun h a b ha hb _ hab ↦ h a b ha hb hab⟩

/-! ### 5. Concrete non-vacuity witness: brute-force `WordRAMDecider (HasKClique k)` -/

private def bfPowMap : Fin 5 → Fin 25 := fun i ↦ ⟨i.val + 10, by omega⟩
private def bfUnpackMap : Fin 8 → Fin 25 := fun i ↦ ⟨i.val + 10, by omega⟩
private def bfCheckMap : Fin 10 → Fin 25 := fun i ↦ ⟨i.val + 10, by omega⟩

private theorem bfPowMap_inj : Function.Injective bfPowMap := fun _ _ h ↦
  Fin.ext (by simpa [bfPowMap] using congrArg Fin.val h)

private theorem bfUnpackMap_inj : Function.Injective bfUnpackMap := fun _ _ h ↦
  Fin.ext (by simpa [bfUnpackMap] using congrArg Fin.val h)

private theorem bfCheckMap_inj : Function.Injective bfCheckMap := fun _ _ h ↦
  Fin.ext (by simpa [bfCheckMap] using congrArg Fin.val h)

/-- Concrete brute-force `k`-clique Word-RAM program (`O(k^2 * (n + 1)^k)` instructions, 25 regs).
- `r0 = inBase` (output bit on exit), `r1 = encLen`, `r2 = workBase (tupleBase)`,
  `r3 = n`, `r4 = k`, `r5 = total (n^k)`, `r6 = iter`, `r7 = found`, `r8 = inBase_saved`,
  `r9 = tmp`, `r10..r19 = callee bank`. -/
def bruteForceKCliqueCode (k : ℕ) : Code .standard 25 :=
  .seq (.op (.copy 8 0))
    (.seq (.op (.load 3 8))
      (.seq (.op (.const 4 k))
        (.seq (.op (.copy 10 3))
          (.seq (.op (.copy 11 4))
            (.seq (powCode.rename bfPowMap)
              (.seq (.op (.copy 5 12))
                (.seq (.op (.const 6 0))
                  (.seq (.op (.const 7 0))
                    (.seq (.loop (.lt 6 5)
                            (.seq (.op (.copy 10 6))
                              (.seq (.op (.copy 11 3))
                                (.seq (.op (.copy 12 2))
                                  (.seq (.op (.copy 13 4))
                                    (.seq (unpackTupleCode.rename bfUnpackMap)
                                      (.seq (.op (.copy 10 8))
                                        (.seq (.op (.copy 11 3))
                                          (.seq (.op (.copy 12 2))
                                            (.seq (.op (.copy 13 4))
                                              (.seq (checkTupleCliqueCode.rename bfCheckMap)
                                                (.seq (.op (.const 9 1))
                                                  (.seq (.branch (.eq 14 9)
                                                          (.op (.const 7 1))
                                                          (.op (.copy 7 7)))
                                                    (.op (.bin .add 6 6 9)))))))))))))))
                          (.op (.copy 0 7)))))))))))

/-- Concrete non-vacuity inhabitant of `WordRAMDecider (HasKClique k) GraphInput.enc` running in
`O(k^2 * (n + 1)^k)` Word-RAM instructions. -/
def kclique_bruteforce_decider (k : ℕ) :
    WordRAMDecider (HasKClique k) GraphInput.enc
      (fun G ↦ G.dim ^ k * (k * (k * 19 + 16) + 25) + k * 4 + 25) where
  r := 25
  hr := by omega
  code := bruteForceKCliqueCode k
  randFree := by
    simp [bruteForceKCliqueCode, Code.IsRandFree, code_isRandFree_rename, powCode_isRandFree,
      unpackTupleCode_isRandFree, checkTupleCliqueCode_isRandFree]
  noWidth := by
    simp [bruteForceKCliqueCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
      powCode_noWidth, unpackTupleCode_noWidth, checkTupleCliqueCode_noWidth]
  workSpace _ := k + 2
  wordBound G := G.dim ^ k + G.dim + k + 4
  exec := by
    intro G w inBase workBase x hr0 _ hr2 hG hdisj hfit _
    have hr0' : x.regs 0 = inBase := hr0
    have hr2' : x.regs 2 = workBase := hr2
    have hfit_all : Fits w (workBase + (k + 2) + (G.dim ^ k + G.dim + k + 4) + 1) := hfit
    have hfit_k : Fits w k := hfit_all.of_le (by omega)
    have hfit1 : Fits w 1 := hfit_all.of_le (by omega)
    have hfit0 : Fits w 0 := fits_zero w
    have hm0 : x.mem inBase = G.dim := by
      have h0 := hG 0 (by rw [GraphInput.enc_length]; omega)
      rw [Nat.add_zero, GraphInput.enc_getElem_zero] at h0
      exact h0
    apply WP.exists_execWithin
    unfold bruteForceKCliqueCode
    wram_exec [hr0', hr2', hm0]
    apply WP.name; intro x1 hx1
    obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
      ExecWithin.rename_post bfPowMap_inj
        (powCode_exec (w := w) (base := G.dim) (exp := k) (x := x1.comap bfPowMap)
          (by rw [Data.comap_regs, hx1]; wram_simp)
          (by rw [Data.comap_regs, hx1]; wram_simp)
          (hfit_all.of_le (by
            have := le_max_left (G.dim ^ k) k; have := le_max_right (G.dim ^ k) k; omega)))
    obtain ⟨_, _, hx2_pow, hx2_mem⟩ := hx2_post
    have hx2_2 : x2.regs 2 = workBase := by
      rw [hx2_fr 2 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr2']
    have hx2_3 : x2.regs 3 = G.dim := by
      rw [hx2_fr 3 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp
    have hx2_4 : x2.regs 4 = k := by
      rw [hx2_fr 4 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp
    have hx2_8 : x2.regs 8 = inBase := by
      rw [hx2_fr 8 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp
    have hx2_12 : x2.regs 12 = G.dim ^ k := by simpa [bfPowMap] using hx2_pow
    have hx2_mem' : x2.mem = x.mem := by
      have hm1 : x1.mem = x.mem := by rw [hx1]; rfl
      have hm2 : x2.mem = x1.mem := by simpa [Data.comap_mem] using hx2_mem
      rw [hm2, hm1]
    refine WP.of_execWithin hx2_exec ?_
    wram_exec [hx2_2, hx2_3, hx2_4, hx2_8, hx2_12]
    apply wp_loop_count (N := G.dim ^ k) (T := k * (k * 19 + 16) + 23)
      (fun it z ↦ z.regs 2 = workBase ∧ z.regs 3 = G.dim ∧ z.regs 4 = k ∧ z.regs 5 = G.dim ^ k ∧
        z.regs 8 = inBase ∧ z.regs 7 ≤ 1 ∧
        (z.regs 7 = 1 ↔ ∃ j < it, ∃ S : List (Fin G.dim),
          S.map Fin.val = tupleOfIter G.dim k j ∧ G.toSimpleGraph.IsNClique k S.toFinset) ∧
        (∀ a, a < workBase → z.mem a = x.mem a))
    · exact fun z hz ↦ hz.2.2.2.1
    · intro z hz hitlt
      obtain ⟨hz2, hz3, hz4, hz5, hz8, hz7le, hz7iff, hzmem⟩ := hz
      set it := z.regs 6
      have hn_pos : 0 < G.dim ∨ k = 0 := by
        cases hdim : G.dim with
        | zero =>
          cases k with
          | zero => exact Or.inr rfl
          | succ k' => rw [hdim, zero_pow (Nat.succ_ne_zero k')] at hitlt; omega
        | succ n' => exact Or.inl (Nat.succ_pos n')
      have hS_ex : ∃ S : List (Fin G.dim), S.length = k ∧
          S.map Fin.val = tupleOfIter G.dim k it := by
        rcases hn_pos with hn | rfl
        · refine ⟨(List.finRange k).map fun j ↦
            ⟨(it / G.dim ^ j.val) % G.dim, Nat.mod_lt _ hn⟩, by simp, ?_⟩
          apply List.ext_getElem <;> simp [tupleOfIter]
        · exact ⟨[], rfl, by simp [tupleOfIter]⟩
      obtain ⟨S, hSlen, hSmap⟩ := hS_ex
      wram_exec [hz2, hz3, hz4, hz5, hz8]
      apply WP.name; intro z1 hz1
      have hz1_mem : z1.mem = z.mem := by rw [hz1]; rfl
      have hunpack : ∃ z2, ExecWithin w (unpackTupleCode.rename bfUnpackMap) z1 z2 (k * 8 + 4) ∧
          MemHolds z2.mem workBase (S.map Fin.val) ∧
          (∀ a, ¬(workBase ≤ a ∧ a < workBase + k) → z2.mem a = z1.mem a) ∧
          (∀ i : Fin 25, (∀ j : Fin 8, bfUnpackMap j ≠ i) → z2.regs i = z1.regs i) := by
        rcases hn_pos with hn | hk0
        · obtain ⟨z2, hz2_exec, ⟨hz2_mem, hz2_mfr⟩, hz2_fr⟩ :=
            ExecWithin.rename_post bfUnpackMap_inj
              (unpackTupleCode_exec (w := w) (iter := it) (n := G.dim) (tupleBase := workBase)
                (r := k) hn (x := z1.comap bfUnpackMap)
                (by rw [Data.comap_regs, hz1]; wram_simp; rfl)
                (by rw [Data.comap_regs, hz1]; wram_simp)
                (by rw [Data.comap_regs, hz1]; wram_simp)
                (by rw [Data.comap_regs, hz1]; wram_simp)
                (hfit_all.of_le (by
                  have := le_max_left it (max G.dim (workBase + k))
                  have := le_max_right it (max G.dim (workBase + k))
                  have := le_max_left G.dim (workBase + k)
                  have := le_max_right G.dim (workBase + k)
                  omega)))
          exact ⟨z2, hz2_exec, by rwa [hSmap],
            fun a ha ↦ by simpa [Data.comap_mem] using hz2_mfr a ha, hz2_fr⟩
        · subst hk0
          have h0 : ∃ z2, ExecWithin w unpackTupleCode (z1.comap bfUnpackMap) z2 4 ∧
              z2.mem = (z1.comap bfUnpackMap).mem := by
            apply WP.exists_execWithin
            unfold unpackTupleCode
            have h0r : (z1.comap bfUnpackMap).regs 0 = it := by
              rw [Data.comap_regs, hz1]; wram_simp; rfl
            have h3r : (z1.comap bfUnpackMap).regs 3 = 0 := by
              rw [Data.comap_regs, hz1]; wram_simp
            wram_exec [h0r, h3r]
            apply WP.loop_exit (by simp [Cond.Holds, Data.comap_regs, hz1, bfUnpackMap])
            exact ⟨by omega, rfl⟩
          obtain ⟨z2, hz2_exec, hz2_m, hz2_fr⟩ := ExecWithin.rename_post bfUnpackMap_inj h0
          refine ⟨z2, hz2_exec, ?_, fun a _ ↦ by simpa [Data.comap_mem] using congrFun hz2_m a,
            hz2_fr⟩
          intro i hi; simp [hSlen] at hi
      obtain ⟨z2, hz2_exec, hz2_S, hz2_mfr, hz2_fr⟩ := hunpack
      have hz2_2 : z2.regs 2 = workBase := by
        rw [hz2_fr 2 (offsetMap_ne (by omega) (by decide)), hz1]; wram_simp [hz2]
      have hz2_3 : z2.regs 3 = G.dim := by
        rw [hz2_fr 3 (offsetMap_ne (by omega) (by decide)), hz1]; wram_simp [hz3]
      have hz2_4 : z2.regs 4 = k := by
        rw [hz2_fr 4 (offsetMap_ne (by omega) (by decide)), hz1]; wram_simp [hz4]
      have hz2_5 : z2.regs 5 = G.dim ^ k := by
        rw [hz2_fr 5 (offsetMap_ne (by omega) (by decide)), hz1]; wram_simp [hz5]
      have hz2_6 : z2.regs 6 = it := by
        rw [hz2_fr 6 (offsetMap_ne (by omega) (by decide)), hz1]; wram_simp; rfl
      have hz2_7 : z2.regs 7 = z.regs 7 := by
        rw [hz2_fr 7 (offsetMap_ne (by omega) (by decide)), hz1]; wram_simp
      have hz2_8 : z2.regs 8 = inBase := by
        rw [hz2_fr 8 (offsetMap_ne (by omega) (by decide)), hz1]; wram_simp [hz8]
      have hz2_below : ∀ a, a < workBase → z2.mem a = x.mem a := fun a ha ↦ by
        rw [hz2_mfr a (by omega), hz1_mem, hzmem a ha]
      have hz2_G : MemHolds z2.mem inBase G.enc :=
        hG.of_eq_on fun a ha1 ha2 ↦ hz2_below a (by omega)
      refine WP.of_execWithin hz2_exec ?_
      wram_exec [hz2_2, hz2_3, hz2_4, hz2_5, hz2_6, hz2_7, hz2_8]
      apply WP.name; intro z3 hz3
      obtain ⟨z4, hz4_exec, hz4_post, hz4_fr⟩ :=
        ExecWithin.rename_post bfCheckMap_inj
          (checkTupleCliqueCode_exec G S (w := w) (inBase := inBase) (tupleBase := workBase)
            (x := z3.comap bfCheckMap)
            (by rw [Data.comap_regs, hz3]; wram_simp)
            (by rw [Data.comap_regs, hz3]; wram_simp)
            (by rw [Data.comap_regs, hz3]; wram_simp)
            (by rw [Data.comap_regs, hz3]; wram_simp; omega)
            (by simpa [Data.comap_mem, hz3] using hz2_G)
            (by simpa [Data.comap_mem, hz3] using hz2_S)
            (hfit_all.of_le (by
              have := le_max_left (inBase + G.enc.length) (workBase + S.length)
              have := le_max_right (inBase + G.enc.length) (workBase + S.length)
              omega)))
      obtain ⟨_, hz4_iff, hz4_mem⟩ := hz4_post
      have hz4_2 : z4.regs 2 = workBase := by
        rw [hz4_fr 2 (offsetMap_ne (by omega) (by decide)), hz3]; wram_simp [hz2_2]
      have hz4_3 : z4.regs 3 = G.dim := by
        rw [hz4_fr 3 (offsetMap_ne (by omega) (by decide)), hz3]; wram_simp [hz2_3]
      have hz4_4 : z4.regs 4 = k := by
        rw [hz4_fr 4 (offsetMap_ne (by omega) (by decide)), hz3]; wram_simp [hz2_4]
      have hz4_5 : z4.regs 5 = G.dim ^ k := by
        rw [hz4_fr 5 (offsetMap_ne (by omega) (by decide)), hz3]; wram_simp [hz2_5]
      have hz4_6 : z4.regs 6 = it := by
        rw [hz4_fr 6 (offsetMap_ne (by omega) (by decide)), hz3]; wram_simp [hz2_6]
      have hz4_7 : z4.regs 7 = z.regs 7 := by
        rw [hz4_fr 7 (offsetMap_ne (by omega) (by decide)), hz3]; wram_simp [hz2_7]
      have hz4_8 : z4.regs 8 = inBase := by
        rw [hz4_fr 8 (offsetMap_ne (by omega) (by decide)), hz3]; wram_simp [hz2_8]
      have hz4_14 : z4.regs 14 = 1 ↔ G.toSimpleGraph.IsNClique k S.toFinset := by
        simpa [bfCheckMap, hSlen] using hz4_iff
      have hz4_below : ∀ a, a < workBase → z4.mem a = x.mem a := fun a ha ↦ by
        have hm3 : z3.mem = z2.mem := by rw [hz3]; rfl
        have hm4 : z4.mem = z3.mem := by simpa [Data.comap_mem] using hz4_mem
        rw [hm4, hm3]; exact hz2_below a ha
      have hfit_it1 : Fits w (it + 1) := hfit_all.of_le (by omega)
      have hz4_exec' : ExecWithin w (checkTupleCliqueCode.rename bfCheckMap) z3 z4
          (k * (k * 19 + 8) + 4) := by rwa [hSlen] at hz4_exec
      have ht_step : (k * 8 + 4) + (k * (k * 19 + 8) + 4) + 15 ≤ k * (k * 19 + 16) + 23 := by
        nlinarith only [Nat.zero_le k]
      refine WP.of_execWithin hz4_exec' ?_
      wram_exec [hz4_2, hz4_3, hz4_4, hz4_5, hz4_6, hz4_7, hz4_8]
      · -- `z4.regs 14 = 1`: found a `k`-clique
        have hcl : G.toSimpleGraph.IsNClique k S.toFinset := hz4_14.mp (by assumption)
        refine ⟨⟨by wram_simp [hz4_2], by wram_simp [hz4_3], by wram_simp [hz4_4],
          by wram_simp [hz4_5], by wram_simp [hz4_8], by wram_simp, ?_, hz4_below⟩,
          by wram_simp [hz4_6]⟩
        wram_simp
        exact ⟨fun _ ↦ ⟨it, Nat.lt_succ_self it, S, hSmap, hcl⟩, fun _ ↦ trivial⟩
      · -- `z4.regs 14 ≠ 1`: `S` is not a `k`-clique
        have hncl : ¬G.toSimpleGraph.IsNClique k S.toFinset := fun h ↦
          ‹¬z4.regs 14 = 1› (hz4_14.mpr h)
        refine ⟨⟨by wram_simp [hz4_2], by wram_simp [hz4_3], by wram_simp [hz4_4],
          by wram_simp [hz4_5], by wram_simp [hz4_8], by wram_simp [hz4_7]; exact hz7le,
          ?_, hz4_below⟩, by wram_simp [hz4_6]⟩
        wram_simp [hz4_7]
        rw [hz7iff]
        constructor
        · rintro ⟨j, hj, S', hS'map, hcl'⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, S', hS'map, hcl'⟩
        · rintro ⟨j, hj, S', hS'map, hcl'⟩
          by_cases hjeq : j = it
          · subst hjeq
            have hS_eq : S' = S :=
              List.map_injective_iff.mpr Fin.val_injective (hS'map.trans hSmap.symm)
            subst hS_eq
            exact absurd hcl' hncl
          · exact ⟨j, by omega, S', hS'map, hcl'⟩
    · wram_simp; exact Nat.zero_le _
    · exact ⟨by wram_simp [hx2_2], by wram_simp [hx2_3], by wram_simp [hx2_4],
        by wram_simp, by wram_simp [hx2_8], by wram_simp,
        by wram_simp; simp, fun a _ ↦ congrFun hx2_mem' a⟩
    · intro y ⟨_, _, _, _, _, hy7le, hy7iff, _⟩ _
      wram_exec
      refine ⟨by
          wram_simp
          rw [show k * (k * 19 + 16) + 23 + 2 = k * (k * 19 + 16) + 25 by omega]
          omega,
        by wram_simp; exact hy7le, ?_⟩
      wram_simp
      rw [hy7iff, hasKClique_iff_exists_tuple]
      constructor
      · rintro ⟨j, _, S, hSmap, hcl⟩
        have hSlen : S.length = k := by
          have := congrArg List.length hSmap; simpa [tupleOfIter_length] using this
        exact ⟨S, hSlen, (pairwise_adj_iff_isNClique S hSlen).mpr hcl⟩
      · rintro ⟨S, hSlen, hadj⟩
        obtain ⟨j, hjlt, hjmap⟩ := tupleOfIter_surj S
        rw [hSlen] at hjlt hjmap
        exact ⟨j, hjlt, S, hjmap.symm, (pairwise_adj_iff_isNClique S hSlen).mp hadj⟩

end Papers.arxiv_2607_08566
