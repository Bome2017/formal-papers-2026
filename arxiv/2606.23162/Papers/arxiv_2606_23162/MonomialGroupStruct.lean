module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupSNF
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant-Factor Decomposition of `MonomialGroup` and Finite Abelian Groups

Completes the bounded modular Smith Normal Form (`snfRun`), extracts the canonical invariant
factors `snfFactors` and basis `snfBasis` (`Lemma \ref{ConBasis}`, `main.tex:190-194`), and
derives the invariant-factor structure theorem `commGroup_equiv_prod_zmod_of_finite` for arbitrary
finite abelian groups directly from `snfMulEquiv`.

## Main definitions

* `snfRun`: deterministic modular SNF state machine producing a diagonal relation matrix with
  invariant-factor divisibility `d₀ ∣ d₁ ∣ … ∣ d_{t-1} ∣ N`.
* `snfFactors`, `snfBasis`, `snfMulEquiv`: extracted invariant factors, basis elements, and
  canonical isomorphism `MonomialGroup K L hK ≃* ∀ i : Fin r, Multiplicative (ZMod (m i))`.

## Main results

* `snfRun_spec`: full algebraic invariant and invariant-factor divisibility of `snfRun`.
* `snfMulEquiv_snfBasis`: `snfMulEquiv` maps `snfBasis i` to the `i`-th standard basis vector.
* `exists_monomialGroup_equiv`, `commGroup_equiv_prod_zmod_of_finite`: every finite abelian group
  admits a monomial-group presentation and an invariant-factor decomposition.
-/

public section

namespace Papers.arxiv_2606_23162

open Finset

/-! ### Full Modular SNF Algorithm (`snfRun`) -/

/-- Find the first pair `(r, c)` with `p.val ≤ r.val`, `p.val ≤ c.val` satisfying predicate `P`. -/
@[expose]
def findSubmatrix {t : ℕ} (p : Fin t) (P : Fin t → Fin t → Bool) : Option (Fin t × Fin t) :=
  (List.finRange t).findSome? fun r =>
    if p.val ≤ r.val then
      (List.finRange t).findSome? fun c =>
        if p.val ≤ c.val && P r c then some (r, c) else none
    else none

private theorem findSubmatrix_some {t : ℕ} {p : Fin t} {P : Fin t → Fin t → Bool}
    {r c : Fin t} (h : findSubmatrix p P = some (r, c)) :
    p.val ≤ r.val ∧ p.val ≤ c.val ∧ P r c = true := by
  unfold findSubmatrix at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨_, r', _, _, hr', _⟩ := h
  split_ifs at hr' with hpr
  · rw [List.findSome?_eq_some_iff] at hr'
    obtain ⟨_, c', _, _, hc', _⟩ := hr'
    split_ifs at hc' with hpc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
      exact ⟨hpr, hpc.1, hpc.2⟩

private theorem findSubmatrix_none {t : ℕ} {p : Fin t} {P : Fin t → Fin t → Bool}
    (h : findSubmatrix p P = none) (r c : Fin t) (hr : p.val ≤ r.val) (hc : p.val ≤ c.val) :
    P r c = false := by
  unfold findSubmatrix at h
  have h1 := List.findSome?_eq_none_iff.mp h r (List.mem_finRange r)
  simp only [hr, ↓reduceIte] at h1
  have h2 := List.findSome?_eq_none_iff.mp h1 c (List.mem_finRange c)
  by_contra htrue
  have hPt : P r c = true := by cases hP : P r c <;> simp_all
  simp [hc, hPt] at h2

/-- Sweep column `p` below `p` using `euclidRowLoop` for `r = p + 1 .. t - 1`. -/
@[expose]
def clearColBelow {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) (st : SNFState K L hK) : SNFState K L hK :=
  (List.finRange t).foldl (fun acc r =>
    if p.val < r.val then euclidRowLoop p r efuel acc else acc) st

/-- Fold characterization of `clearColBelow`. -/
theorem clearColBelow_eq {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) (st : SNFState K L hK) :
    clearColBelow p efuel st = (List.finRange t).foldl (fun acc r =>
      if p.val < r.val then euclidRowLoop p r efuel acc else acc) st := rfl

/-- Sweep row `p` right of `p` using `euclidColLoop` for `c = p + 1 .. t - 1`. -/
@[expose]
def clearRowRight {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) (st : SNFState K L hK) : SNFState K L hK :=
  (List.finRange t).foldl (fun acc c =>
    if p.val < c.val then euclidColLoop p c efuel acc else acc) st

/-- Fold characterization of `clearRowRight`. -/
theorem clearRowRight_eq {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) (st : SNFState K L hK) :
    clearRowRight p efuel st = (List.finRange t).foldl (fun acc c =>
      if p.val < c.val then euclidColLoop p c efuel acc else acc) st := rfl

private theorem foldl_clearColBelow_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p : Fin t) (efuel : ℕ) (l : List (Fin t)) (st : SNFState K L hK)
    (hst : SNFInv st) (hp : PrefixDiag p.val st) :
    let st' := l.foldl (fun acc r => if p.val < r.val then euclidRowLoop p r efuel acc else acc) st
    SNFInv st' ∧ PrefixDiag p.val st' := by
  induction l generalizing st with
  | nil => exact ⟨hst, hp⟩
  | cons r tl ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · have hne : r ≠ p := fun h => by subst h; omega
      exact ih _ (euclidRowLoop_inv hne efuel hst)
        (euclidRowLoop_prefixDiag le_rfl (le_of_lt hlt) efuel hp)
    · exact ih st hst hp

private theorem foldl_clearRowRight_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p : Fin t) (efuel : ℕ) (l : List (Fin t)) (st : SNFState K L hK)
    (hst : SNFInv st) (hp : PrefixDiag p.val st) :
    let st' := l.foldl (fun acc c => if p.val < c.val then euclidColLoop p c efuel acc else acc) st
    SNFInv st' ∧ PrefixDiag p.val st' := by
  induction l generalizing st with
  | nil => exact ⟨hst, hp⟩
  | cons c tl ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · have hne : c ≠ p := fun h => by subst h; omega
      exact ih _ (euclidColLoop_inv hne efuel hst)
        (euclidColLoop_prefixDiag le_rfl (le_of_lt hlt) efuel hp)
    · exact ih st hst hp

private theorem clearColBelow_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p : Fin t) {st : SNFState K L hK} (hst : SNFInv st)
    (hp : PrefixDiag p.val st) (hpos : 0 < st.mat p p) :
    let N := ∏ i : Fin t, K i
    let k := Nat.log 2 N + 1
    let st' := clearColBelow p (2 * k + 2) st
    SNFInv st' ∧ PrefixDiag p.val st' ∧ 0 < st'.mat p p ∧ st'.mat p p ∣ st.mat p p ∧
      ∀ r : Fin t, p.val < r.val → st'.mat r p = 0 := by
  set N : ℕ := ∏ i : Fin t, K i
  set k : ℕ := Nat.log 2 N + 1
  have hlt2k : ∀ x < N, x < 2 ^ k := fun x hx =>
    lt_trans hx (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  suffices hgen : ∀ (l : List (Fin t)) (acc : SNFState K L hK),
      SNFInv acc → PrefixDiag p.val acc → 0 < acc.mat p p →
      let out := l.foldl
        (fun a r => if p.val < r.val then euclidRowLoop p r (2 * k + 2) a else a) acc
      SNFInv out ∧ PrefixDiag p.val out ∧ 0 < out.mat p p ∧ out.mat p p ∣ acc.mat p p ∧
        (∀ r ∈ l, p.val < r.val → out.mat r p = 0) ∧
        (∀ r : Fin t, r ∉ l → r ≠ p → out.mat r p = acc.mat r p) by
    have h := hgen (List.finRange t) st hst hp hpos
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr => h.2.2.2.2.1 r (List.mem_finRange r) hr⟩
  intro l
  induction l with
  | nil =>
    intro acc hacc hpa hposa
    exact ⟨hacc, hpa, hposa, dvd_refl _, fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl⟩
  | cons r tl ih =>
    intro acc hacc hpa hposa
    dsimp only [List.foldl_cons]
    by_cases hr : p.val < r.val
    · simp only [hr, ↓reduceIte]
      have hne : r ≠ p := fun h => by subst h; omega
      set acc₁ := euclidRowLoop p r (2 * k + 2) acc
      have hinv₁ : SNFInv acc₁ := euclidRowLoop_inv hne _ hacc
      have hpa₁ : PrefixDiag p.val acc₁ := euclidRowLoop_prefixDiag le_rfl (le_of_lt hr) _ hpa
      obtain ⟨hzero_r, hgcd_r⟩ := euclidRowLoop_spec hne k acc hacc.1 (hlt2k _ (hacc.1 p p))
      have hpos₁ : 0 < acc₁.mat p p := by
        rw [hgcd_r]; exact Nat.gcd_pos_of_pos_left _ hposa
      have hdvd₁ : acc₁.mat p p ∣ acc.mat p p := by rw [hgcd_r]; exact Nat.gcd_dvd_left _ _
      obtain ⟨hinv₂, hpa₂, hpos₂, hdvd₂, hall_tl, hkeep_tl⟩ := ih acc₁ hinv₁ hpa₁ hpos₁
      refine ⟨hinv₂, hpa₂, hpos₂, hdvd₂.trans hdvd₁, ?_, ?_⟩
      · intro r' hr' hpr'
        rcases List.mem_cons.mp hr' with heq | hmem
        · subst r'
          by_cases hrt : r ∈ tl
          · exact hall_tl r hrt hpr'
          · rw [hkeep_tl r hrt hne]; exact hzero_r
        · exact hall_tl r' hmem hpr'
      · intro r' hnot hnep
        have h1 : r' ≠ r := fun h => hnot (by simp [h])
        have h2 : r' ∉ tl := fun h => hnot (List.mem_cons_of_mem r h)
        rw [hkeep_tl r' h2 hnep, euclidRowLoop_other_row hnep h1]
    · simp only [hr, ↓reduceIte]
      obtain ⟨hinv₂, hpa₂, hpos₂, hdvd₂, hall_tl, hkeep_tl⟩ := ih acc hacc hpa hposa
      refine ⟨hinv₂, hpa₂, hpos₂, hdvd₂, ?_, ?_⟩
      · intro r' hr' hpr'
        rcases List.mem_cons.mp hr' with heq | hmem
        · subst r'
          exact absurd hpr' hr
        · exact hall_tl r' hmem hpr'
      · intro r' hnot hnep
        exact hkeep_tl r' (fun h => hnot (List.mem_cons_of_mem r h)) hnep

private theorem clearRowRight_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p : Fin t) {st : SNFState K L hK} (hst : SNFInv st)
    (hp : PrefixDiag p.val st) (hpos : 0 < st.mat p p) :
    let N := ∏ i : Fin t, K i
    let k := Nat.log 2 N + 1
    let st' := clearRowRight p (2 * k + 2) st
    SNFInv st' ∧ PrefixDiag p.val st' ∧ 0 < st'.mat p p ∧ st'.mat p p ∣ st.mat p p ∧
      (∀ c : Fin t, p.val < c.val → st'.mat p c = 0) ∧
      (st'.mat p p = st.mat p p →
        ∀ r : Fin t, p.val < r.val → st.mat r p = 0 → st'.mat r p = 0) := by
  set N : ℕ := ∏ i : Fin t, K i
  set k : ℕ := Nat.log 2 N + 1
  have hlt2k : ∀ x < N, x < 2 ^ k := fun x hx =>
    lt_trans hx (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  -- When a single euclidColLoop preserves mat p p (i.e. mat p p ∣ mat p c), NO column swaps occur,
  -- so column p is untouched!
  have hcol_pres : ∀ (c : Fin t) (hne : c ≠ p) (acc : SNFState K L hK),
      SNFInv acc → 0 < acc.mat p p →
      (euclidColLoop p c (2 * k + 2) acc).mat p p = acc.mat p p →
      ∀ r : Fin t, (euclidColLoop p c (2 * k + 2) acc).mat r p = acc.mat r p := by
    intro c hne acc hacc hposa hsame r
    have hgcd := (euclidColLoop_spec hne k acc hacc.1 (hlt2k _ (hacc.1 p p))).2
    rw [hsame] at hgcd
    have hdvd_pc : acc.mat p p ∣ acc.mat p c := by
      have := Nat.gcd_dvd_right (acc.mat p p) (acc.mat p c)
      rwa [← hgcd] at this
    have hmod0 : acc.mat p c % acc.mat p p = 0 := Nat.mod_eq_zero_of_dvd hdvd_pc
    simp only [euclidColLoop_succ]
    by_cases hpc0 : acc.mat p c = 0
    · simp [hpc0]
    · have happ0 : acc.mat p p ≠ 0 := Nat.ne_of_gt hposa
      simp only [hpc0, happ0, ↓reduceIte]
      have hst1_pc : (subColMod c p (acc.mat p c / acc.mat p p) acc).mat p c = 0 := by
        simp only [subColMod_mat, ite_true]
        rw [subMod_mul_div (hacc.1 p c), hmod0]
      simp only [hst1_pc, ↓reduceIte]
      simp only [subColMod_mat, hne.symm, ↓reduceIte]
  suffices hgen : ∀ (l : List (Fin t)) (acc : SNFState K L hK),
      SNFInv acc → PrefixDiag p.val acc → 0 < acc.mat p p →
      let out := l.foldl
        (fun a c => if p.val < c.val then euclidColLoop p c (2 * k + 2) a else a) acc
      SNFInv out ∧ PrefixDiag p.val out ∧ 0 < out.mat p p ∧ out.mat p p ∣ acc.mat p p ∧
        (∀ c ∈ l, p.val < c.val → out.mat p c = 0) ∧
        (∀ c : Fin t, c ∉ l → c ≠ p → out.mat p c = acc.mat p c) ∧
        (out.mat p p = acc.mat p p → ∀ r : Fin t, out.mat r p = acc.mat r p) by
    have h := hgen (List.finRange t) st hst hp hpos
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      fun c hc => h.2.2.2.2.1 c (List.mem_finRange c) hc,
      fun hsame r _ hr0 => (h.2.2.2.2.2.2 hsame r).trans hr0⟩
  intro l
  induction l with
  | nil =>
    intro acc hacc hpa hposa
    exact ⟨hacc, hpa, hposa, dvd_refl _, fun _ h => absurd h List.not_mem_nil,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons c tl ih =>
    intro acc hacc hpa hposa
    dsimp only [List.foldl_cons]
    by_cases hc : p.val < c.val
    · simp only [hc, ↓reduceIte]
      have hne : c ≠ p := fun h => by subst h; omega
      set acc₁ := euclidColLoop p c (2 * k + 2) acc
      have hinv₁ : SNFInv acc₁ := euclidColLoop_inv hne _ hacc
      have hpa₁ : PrefixDiag p.val acc₁ := euclidColLoop_prefixDiag le_rfl (le_of_lt hc) _ hpa
      obtain ⟨hzero_c, hgcd_c⟩ := euclidColLoop_spec hne k acc hacc.1 (hlt2k _ (hacc.1 p p))
      have hpos₁ : 0 < acc₁.mat p p := by
        rw [hgcd_c]; exact Nat.gcd_pos_of_pos_left _ hposa
      have hdvd₁ : acc₁.mat p p ∣ acc.mat p p := by rw [hgcd_c]; exact Nat.gcd_dvd_left _ _
      obtain ⟨hinv₂, hpa₂, hpos₂, hdvd₂, hall_tl, hkeep_tl, hcol_tl⟩ := ih acc₁ hinv₁ hpa₁ hpos₁
      refine ⟨hinv₂, hpa₂, hpos₂, hdvd₂.trans hdvd₁, ?_, ?_, ?_⟩
      · intro c' hc' hpc'
        rcases List.mem_cons.mp hc' with heq | hmem
        · subst c'
          by_cases hct : c ∈ tl
          · exact hall_tl c hct hpc'
          · rw [hkeep_tl c hct hne]; exact hzero_c
        · exact hall_tl c' hmem hpc'
      · intro c' hnot hnep
        have h1 : c' ≠ c := fun h => hnot (by simp [h])
        have h2 : c' ∉ tl := fun h => hnot (List.mem_cons_of_mem c h)
        rw [hkeep_tl c' h2 hnep, euclidColLoop_other_col hnep h1]
      · intro hsame r
        have hle₁ : acc₁.mat p p ≤ acc.mat p p := Nat.le_of_dvd hposa hdvd₁
        have hle₂ : (tl.foldl (fun a c =>
            if p.val < c.val then euclidColLoop p c (2 * k + 2) a else a) acc₁).mat p p ≤
            acc₁.mat p p := Nat.le_of_dvd hpos₁ hdvd₂
        have hsame₁ : acc₁.mat p p = acc.mat p p := by omega
        have hsame₂ : (tl.foldl (fun a c =>
            if p.val < c.val then euclidColLoop p c (2 * k + 2) a else a) acc₁).mat p p =
            acc₁.mat p p := by omega
        rw [hcol_tl hsame₂ r, hcol_pres c hne acc hacc hposa hsame₁ r]
    · simp only [hc, ↓reduceIte]
      obtain ⟨hinv₂, hpa₂, hpos₂, hdvd₂, hall_tl, hkeep_tl, hcol_tl⟩ := ih acc hacc hpa hposa
      refine ⟨hinv₂, hpa₂, hpos₂, hdvd₂, ?_, ?_, hcol_tl⟩
      · intro c' hc' hpc'
        rcases List.mem_cons.mp hc' with heq | hmem
        · subst c'
          exact absurd hpc' hc
        · exact hall_tl c' hmem hpc'
      · intro c' hnot hnep
        exact hkeep_tl c' (fun h => hnot (List.mem_cons_of_mem c h)) hnep

/-- Single pivot phase at index `p` assuming `0 < st.mat p p` (or all zero submatrix): either
reaches `PrefixDiag (p.val + 1)` or halves `st.mat p p` (`2 * st'.mat p p ≤ st.mat p p`). -/
@[expose]
def snfPivotPhase {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) (st : SNFState K L hK) : SNFState K L hK :=
  if st.mat p p = 0 then
    match findSubmatrix p (fun r c => decide (st.mat r c ≠ 0)) with
    | none => st
    | some (r, c) => swapCols p c (swapRows p r st)
  else
    let st₁ := clearColBelow p efuel st
    let st₂ := clearRowRight p efuel st₁
    if st₂.mat p p < st.mat p p then st₂
    else
      let st₃ := gcdDiag p st₂
      if st₃.mat p p < st.mat p p then st₃
      else
        let d := st₃.mat p p
        match findSubmatrix p (fun r c =>
            decide (p.val < r.val ∧ p.val < c.val ∧ st₃.mat r c % d ≠ 0)) with
        | none => st₃
        | some (r, c) =>
          let st₄ := addRowMod p r st₃
          euclidColLoop p c efuel st₄

/-- Case-split characterization of `snfPivotPhase`. -/
theorem snfPivotPhase_eq {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) (st : SNFState K L hK) :
    snfPivotPhase p efuel st =
      if st.mat p p = 0 then
        match findSubmatrix p (fun r c => decide (st.mat r c ≠ 0)) with
        | none => st
        | some (r, c) => swapCols p c (swapRows p r st)
      else
        let st₁ := clearColBelow p efuel st
        let st₂ := clearRowRight p efuel st₁
        if st₂.mat p p < st.mat p p then st₂
        else
          let st₃ := gcdDiag p st₂
          if st₃.mat p p < st.mat p p then st₃
          else
            let d := st₃.mat p p
            match findSubmatrix p (fun r c =>
                decide (p.val < r.val ∧ p.val < c.val ∧ st₃.mat r c % d ≠ 0)) with
            | none => st₃
            | some (r, c) =>
              let st₄ := addRowMod p r st₃
              euclidColLoop p c efuel st₄ := rfl

/-- Bounded loop of pivot phases for index `p`. -/
@[expose]
def snfPivotLoop {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) : ℕ → SNFState K L hK → SNFState K L hK
  | 0, st => st
  | fuel + 1, st => snfPivotLoop p efuel fuel (snfPivotPhase p efuel st)

private theorem snfPivotPhase_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p : Fin t) {st : SNFState K L hK}
    (hst : SNFInv st) (hp : PrefixDiag p.val st) :
    let N := ∏ i : Fin t, K i
    let k := Nat.log 2 N + 1
    let st' := snfPivotPhase p (2 * k + 2) st
    SNFInv st' ∧ PrefixDiag p.val st' ∧
      (PrefixDiag (p.val + 1) st' ∨
        (st.mat p p = 0 ∧ 0 < st'.mat p p) ∨
        (0 < st'.mat p p ∧ 2 * st'.mat p p ≤ st.mat p p)) := by
  set N : ℕ := ∏ i : Fin t, K i with hN_def
  set k : ℕ := Nat.log 2 N + 1
  have hN_pos : 0 < N := prod_K_pos K hK
  have hlt2k : ∀ x < N, x < 2 ^ k := fun x hx =>
    lt_trans hx (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  dsimp only [snfPivotPhase]
  by_cases hpp0 : st.mat p p = 0
  · simp only [hpp0, ↓reduceIte]
    cases hfind : findSubmatrix p (fun r c => decide (st.mat r c ≠ 0)) with
    | none =>
      refine ⟨hst, hp, Or.inl ?_⟩
      have hall0 : ∀ r c : Fin t, p.val ≤ r.val → p.val ≤ c.val → st.mat r c = 0 := by
        intro r c hr hc
        have hf := findSubmatrix_none hfind r c hr hc
        simpa using hf
      obtain ⟨h0, hN, hdd, hsub⟩ := hp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij hne
        by_cases hlt : i.val < p.val ∨ j.val < p.val
        · exact h0 i j hlt hne
        · exact hall0 i j (by omega) (by omega)
      · intro i hi
        by_cases hip : i.val < p.val
        · exact hN i hip
        · have heq : i = p := Fin.ext (by omega)
          subst i; simp [hpp0]
      · intro i j hi hj hij
        by_cases hjp : j.val < p.val
        · exact hdd i j (by omega) hjp hij
        · have heq : j = p := Fin.ext (by omega)
          subst j; simp only [hpp0, ↓reduceIte]
          by_cases hip : i.val < p.val
          · exact hN i hip
          · have : i = p := Fin.ext (by omega)
            subst i; simp [hpp0]
      · intro i r c hi hr hc
        rw [hall0 r c (by omega) (by omega)]; exact dvd_zero _
    | some rc =>
      rcases rc with ⟨r, c⟩
      obtain ⟨hpr, hpc, hne0⟩ := findSubmatrix_some hfind
      have hne0' : st.mat r c ≠ 0 := by simpa using hne0
      have hinv1 := swapCols_inv p c (swapRows_inv p r hst)
      have hp1 := prefixDiag_swapCols le_rfl hpc (prefixDiag_swapRows le_rfl hpr hp)
      have hpos' : 0 < (swapCols p c (swapRows p r st)).mat p p := by
        simp only [swapCols_mat, swapRows_mat, Equiv.swap_apply_left]
        exact Nat.pos_of_ne_zero hne0'
      exact ⟨hinv1, hp1, Or.inr (Or.inl ⟨trivial, hpos'⟩)⟩
  · simp only [hpp0, ↓reduceIte]
    have hpos : 0 < st.mat p p := Nat.pos_of_ne_zero hpp0
    obtain ⟨hinv1, hp1, hpos1, hdvd1, hcol0⟩ := clearColBelow_spec p hst hp hpos
    set st₁ := clearColBelow p (2 * k + 2) st
    obtain ⟨hinv2, hp2, hpos2, hdvd2, hrow0, hcol_keep⟩ := clearRowRight_spec p hinv1 hp1 hpos1
    set st₂ := clearRowRight p (2 * k + 2) st₁
    have hdvd12 : st₂.mat p p ∣ st.mat p p := hdvd2.trans hdvd1
    by_cases hdrop1 : st₂.mat p p < st.mat p p
    · simp only [hdrop1, ↓reduceIte]
      have hhalf : 2 * st₂.mat p p ≤ st.mat p p := by
        obtain ⟨q, hq⟩ := hdvd12
        have hq2 : 2 ≤ q := by
          by_contra hlt; have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> omega
        nlinarith
      exact ⟨hinv2, hp2, Or.inr (Or.inr ⟨hpos2, hhalf⟩)⟩
    · simp only [hdrop1, ↓reduceIte]
      have hle2 : st₂.mat p p ≤ st.mat p p := Nat.le_of_dvd hpos hdvd12
      have hle1 : st₁.mat p p ≤ st.mat p p := Nat.le_of_dvd hpos hdvd1
      have hle21 : st₂.mat p p ≤ st₁.mat p p := Nat.le_of_dvd hpos1 hdvd2
      have hsame2 : st₂.mat p p = st.mat p p := by omega
      have hsame21 : st₂.mat p p = st₁.mat p p := by omega
      have hcol0_2 : ∀ r : Fin t, p.val < r.val → st₂.mat r p = 0 := fun r hr =>
        hcol_keep hsame21 r hr (hcol0 r hr)
      have hrow_all0 : ∀ j : Fin t, j ≠ p → st₂.mat p j = 0 := by
        intro j hj
        by_cases hlt : j.val < p.val
        · exact hp2.1 p j (Or.inr hlt) hj.symm
        · exact hrow0 j (by have : j.val ≠ p.val := fun h => hj (Fin.ext h); omega)
      have hcol_all0 : ∀ i : Fin t, i ≠ p → st₂.mat i p = 0 := by
        intro i hi
        by_cases hlt : i.val < p.val
        · exact hp2.1 i p (Or.inl hlt) hi
        · exact hcol0_2 i (by have : i.val ≠ p.val := fun h => hi (Fin.ext h); omega)
      set st₃ := gcdDiag p st₂
      have hinv3 : SNFInv st₃ := gcdDiag_inv p hinv2 hrow_all0
      have hp3 : PrefixDiag p.val st₃ := prefixDiag_gcdDiag le_rfl hp2
      have hgcd_lt : Nat.gcd (st₂.mat p p) N < N :=
        lt_of_le_of_lt (Nat.le_of_dvd hpos2 (Nat.gcd_dvd_left _ _)) (hinv2.1 p p)
      have hst3_pp : st₃.mat p p = Nat.gcd (st₂.mat p p) N := by
        simp only [st₃, gcdDiag_mat, and_self, ↓reduceIte]
        exact Nat.mod_eq_of_lt hgcd_lt
      have hpos3 : 0 < st₃.mat p p := by rw [hst3_pp]; exact Nat.gcd_pos_of_pos_left _ hpos2
      have hdvd3 : st₃.mat p p ∣ st.mat p p := by
        rw [hst3_pp, hsame2]; exact Nat.gcd_dvd_left _ _
      by_cases hdrop2 : st₃.mat p p < st.mat p p
      · simp only [hdrop2, ↓reduceIte]
        have hhalf : 2 * st₃.mat p p ≤ st.mat p p := by
          obtain ⟨q, hq⟩ := hdvd3
          have hq2 : 2 ≤ q := by
            by_contra hlt; have : q = 0 ∨ q = 1 := by omega
            rcases this with rfl | rfl <;> omega
          nlinarith
        exact ⟨hinv3, hp3, Or.inr (Or.inr ⟨hpos3, hhalf⟩)⟩
      · simp only [hdrop2, ↓reduceIte]
        have hsame3 : st₃.mat p p = st.mat p p :=
          le_antisymm (Nat.le_of_dvd hpos hdvd3) (by omega)
        have hd_dvd_N : st₃.mat p p ∣ N := by rw [hst3_pp]; exact Nat.gcd_dvd_right _ _
        have hrow_all0_3 : ∀ j : Fin t, j ≠ p → st₃.mat p j = 0 := by
          intro j hj; simp [st₃, gcdDiag_mat, hj, hrow_all0 j hj]
        have hcol_all0_3 : ∀ i : Fin t, i ≠ p → st₃.mat i p = 0 := by
          intro i hi; simp [st₃, gcdDiag_mat, hi, hcol_all0 i hi]
        cases hfind : findSubmatrix p (fun r c =>
            decide (p.val < r.val ∧ p.val < c.val ∧ st₃.mat r c % st₃.mat p p ≠ 0)) with
        | none =>
          refine ⟨hinv3, hp3, Or.inl ?_⟩
          obtain ⟨h0, hN, hdd, hsub⟩ := hp3
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i j hij hne
            by_cases hlt : i.val < p.val ∨ j.val < p.val
            · exact h0 i j hlt hne
            · rcases hij with hi | hj
              · have : i = p := Fin.ext (by omega)
                subst i; exact hrow_all0_3 j hne.symm
              · have : j = p := Fin.ext (by omega)
                subst j; exact hcol_all0_3 i hne
          · intro i hi
            by_cases hip : i.val < p.val
            · exact hN i hip
            · have : i = p := Fin.ext (by omega)
              subst i; dsimp only; simp only [Nat.ne_of_gt hpos3, ↓reduceIte]; exact hd_dvd_N
          · intro i j hi hj hij
            by_cases hjp : j.val < p.val
            · exact hdd i j (by omega) hjp hij
            · have : j = p := Fin.ext (by omega)
              subst j
              by_cases hip : i.val < p.val
              · simpa [Nat.ne_of_gt hpos3] using hsub i p p hip le_rfl le_rfl
              · have : i = p := Fin.ext (by omega)
                subst i; exact dvd_refl _
          · intro i r c hi hr hc
            by_cases hip : i.val < p.val
            · exact hsub i r c hip (by omega) (by omega)
            · have : i = p := Fin.ext (by omega)
              subst i
              simp only [Nat.ne_of_gt hpos3, ↓reduceIte]
              have hf := findSubmatrix_none hfind r c (by omega) (by omega)
              have hmod0 : st₃.mat r c % st₃.mat p p = 0 := by
                have hr' : p.val < r.val := by omega
                have hc' : p.val < c.val := by omega
                simpa [hr', hc'] using hf
              exact Nat.dvd_of_mod_eq_zero hmod0
        | some rc =>
          rcases rc with ⟨r, c⟩
          obtain ⟨_, _, hcond⟩ := findSubmatrix_some hfind
          have ⟨hpr, hpc, hmodne⟩ :
              p.val < r.val ∧ p.val < c.val ∧ st₃.mat r c % st₃.mat p p ≠ 0 := by
            simpa using hcond
          have hne_r : p ≠ r := fun h => by subst h; omega
          have hne_c : c ≠ p := fun h => by subst h; omega
          let st₄ := addRowMod p r st₃
          have hinv4 : SNFInv st₄ := addRowMod_inv hne_r hinv3
          have hp4 : PrefixDiag p.val st₄ := prefixDiag_addRowMod le_rfl (le_of_lt hpr) hp3
          have hst4_pp : st₄.mat p p = st₃.mat p p := by
            simp only [st₄, addRowMod_mat, ite_true, hcol_all0_3 r hne_r.symm, add_zero]
            exact Nat.mod_eq_of_lt (hinv3.1 p p)
          have hst4_pc : st₄.mat p c = st₃.mat r c := by
            simp only [st₄, addRowMod_mat, ite_true, hrow_all0_3 c hne_c, zero_add]
            exact Nat.mod_eq_of_lt (hinv3.1 r c)
          let st₅ := euclidColLoop p c (2 * k + 2) st₄
          have hinv5 : SNFInv st₅ := euclidColLoop_inv hne_c _ hinv4
          have hp5 : PrefixDiag p.val st₅ := euclidColLoop_prefixDiag le_rfl (le_of_lt hpc) _ hp4
          obtain ⟨_, hgcd5⟩ := euclidColLoop_spec hne_c k st₄ hinv4.1 (hlt2k _ (hinv4.1 p p))
          have hpos5 : 0 < st₅.mat p p := by
            rw [hgcd5, hst4_pp]; exact Nat.gcd_pos_of_pos_left _ hpos3
          have hdvd5 : st₅.mat p p ∣ st.mat p p := by
            rw [hgcd5, hst4_pp, hsame3]; exact Nat.gcd_dvd_left _ _
          have hne5 : st₅.mat p p ≠ st₃.mat p p := by
            intro hEq
            have hdvd_rc : st₃.mat p p ∣ st₃.mat r c := by
              have := Nat.gcd_dvd_right (st₄.mat p p) (st₄.mat p c)
              rw [← hgcd5, hEq, hst4_pc] at this
              exact this
            exact hmodne (Nat.mod_eq_zero_of_dvd hdvd_rc)
          have hlt5 : st₅.mat p p < st.mat p p := by
            have hle := Nat.le_of_dvd hpos hdvd5
            omega
          have hhalf : 2 * st₅.mat p p ≤ st.mat p p := by
            obtain ⟨q, hq⟩ := hdvd5
            have hq2 : 2 ≤ q := by
              by_contra hlt; have : q = 0 ∨ q = 1 := by omega
              rcases this with rfl | rfl <;> omega
            nlinarith
          exact ⟨hinv5, hp5, Or.inr (Or.inr ⟨hpos5, hhalf⟩)⟩

/-- `snfPivotPhase` preserves `PrefixDiag (p.val + 1)` once achieved! -/
private theorem snfPivotPhase_fixed {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p : Fin t) (efuel : ℕ) {st : SNFState K L hK}
    (hst : SNFInv st) (hp1 : PrefixDiag (p.val + 1) st) :
    PrefixDiag (p.val + 1) (snfPivotPhase p efuel st) ∧ SNFInv (snfPivotPhase p efuel st) := by
  have hp : PrefixDiag p.val st :=
    ⟨fun i j hij hne => hp1.1 i j (by rcases hij with h | h <;> [left; right] <;> omega) hne,
     fun i hi => hp1.2.1 i (by omega),
     fun i j hi hj hij => hp1.2.2.1 i j (by omega) (by omega) hij,
     fun i r c hi hr hc => by
       by_cases hrc : r.val = p.val ∨ c.val = p.val
       · rcases hrc with hrp | hcp
         · have hr_eq : r = p := Fin.ext hrp; subst r
           by_cases hcp' : c = p
           · subst c
             have hd := hp1.2.2.1 i p (by omega) (Nat.lt_succ_self _) (le_of_lt hi)
             by_cases h0 : st.mat p p = 0
             · rw [h0]; exact dvd_zero _
             · simpa [h0] using hd
           · rw [hp1.1 p c (Or.inl (Nat.lt_succ_self _)) (Ne.symm hcp')]; exact dvd_zero _
         · have hc_eq : c = p := Fin.ext hcp; subst c
           by_cases hrp' : r = p
           · subst r
             have hd := hp1.2.2.1 i p (by omega) (Nat.lt_succ_self _) (le_of_lt hi)
             by_cases h0 : st.mat p p = 0
             · rw [h0]; exact dvd_zero _
             · simpa [h0] using hd
           · rw [hp1.1 r p (Or.inr (Nat.lt_succ_self _)) hrp']; exact dvd_zero _
       · exact hp1.2.2.2 i r c (by omega) (by omega) (by omega)⟩
  dsimp only [snfPivotPhase]
  by_cases hpp0 : st.mat p p = 0
  · simp only [hpp0, ↓reduceIte]
    have hnone : findSubmatrix p (fun r c => decide (st.mat r c ≠ 0)) = none := by
      cases h : findSubmatrix p (fun r c => decide (st.mat r c ≠ 0)) with
      | none => rfl
      | some rc =>
        rcases rc with ⟨r, c⟩
        obtain ⟨hpr, hpc, hne⟩ := findSubmatrix_some h
        have hne' : st.mat r c ≠ 0 := by simpa using hne
        by_cases h1 : r = p ∧ c = p
        · exact absurd (by rw [h1.1, h1.2]; exact hpp0) hne'
        · by_cases h2 : r = p
          · subst r
            exact absurd
              (hp1.1 p c (Or.inl (Nat.lt_succ_self _)) (fun hc => h1 ⟨rfl, hc.symm⟩)) hne'
          · by_cases h3 : c = p
            · subst c; exact absurd (hp1.1 r p (Or.inr (Nat.lt_succ_self _)) h2) hne'
            · have hrgt : p.val < r.val := by
                have : r.val ≠ p.val := fun h => h2 (Fin.ext h); omega
              have hdvd := hp1.2.2.2 p r c (Nat.lt_succ_self _) hrgt
                (by have : c.val ≠ p.val := fun h => h3 (Fin.ext h); omega)
              simp only [hpp0, ite_true] at hdvd
              have hlt := hst.1 r c
              have h0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
              exact absurd h0 hne'
    rw [hnone]; exact ⟨hp1, hst⟩
  · simp only [hpp0, ↓reduceIte]
    have hcol0 : ∀ r : Fin t, p.val < r.val → st.mat r p = 0 := fun r hr =>
      hp1.1 r p (Or.inr (Nat.lt_succ_self _)) (fun h => by subst h; omega)
    have hrow0 : ∀ c : Fin t, p.val < c.val → st.mat p c = 0 := fun c hc =>
      hp1.1 p c (Or.inl (Nat.lt_succ_self _)) (fun h => by subst h; omega)
    have hst1_eq : clearColBelow p efuel st = st := by
      unfold clearColBelow
      suffices ∀ l : List (Fin t),
          l.foldl (fun acc r =>
            if p.val < r.val then euclidRowLoop p r efuel acc else acc) st = st from
        this _
      intro l; induction l with
      | nil => rfl
      | cons r tl ih =>
        dsimp only [List.foldl_cons]
        split_ifs with hr
        · have heq : euclidRowLoop p r efuel st = st := by
            cases efuel with
            | zero => rfl
            | succ n => simp [euclidRowLoop_succ, hcol0 r hr]
          rw [heq, ih]
        · exact ih
    have hst2_eq : clearRowRight p efuel st = st := by
      unfold clearRowRight
      suffices ∀ l : List (Fin t),
          l.foldl (fun acc c =>
            if p.val < c.val then euclidColLoop p c efuel acc else acc) st = st from
        this _
      intro l; induction l with
      | nil => rfl
      | cons c tl ih =>
        dsimp only [List.foldl_cons]
        split_ifs with hc
        · have heq : euclidColLoop p c efuel st = st := by
            cases efuel with
            | zero => rfl
            | succ n => simp [euclidColLoop_succ, hrow0 c hc]
          rw [heq, ih]
        · exact ih
    rw [hst1_eq, hst2_eq]
    simp only [lt_irrefl, ↓reduceIte]
    have hd_dvd_N : st.mat p p ∣ ∏ i : Fin t, K i := by
      simpa [hpp0] using hp1.2.1 p (Nat.lt_succ_self _)
    have hst3_eq : gcdDiag p st = st := by
      ext r c
      · simp only [gcdDiag_mat]
        split_ifs with h
        · rcases h with ⟨hrp, hcp⟩; subst r; subst c
          rw [Nat.gcd_eq_left hd_dvd_N, Nat.mod_eq_of_lt (hst.1 p p)]
        · rfl
      · rfl
    rw [hst3_eq]
    simp only [lt_irrefl, ↓reduceIte]
    have hnone : findSubmatrix p (fun r c =>
        decide (p.val < r.val ∧ p.val < c.val ∧ st.mat r c % st.mat p p ≠ 0)) = none := by
      cases h : findSubmatrix p (fun r c =>
          decide (p.val < r.val ∧ p.val < c.val ∧ st.mat r c % st.mat p p ≠ 0)) with
      | none => rfl
      | some rc =>
        rcases rc with ⟨r, c⟩
        obtain ⟨_, _, hc⟩ := findSubmatrix_some h
        have ⟨hpr, hpc, hne⟩ : p.val < r.val ∧ p.val < c.val ∧ st.mat r c % st.mat p p ≠ 0 := by
          simpa using hc
        have hdvd := hp1.2.2.2 p r c (Nat.lt_succ_self _) hpr hpc
        simp only [hpp0, ↓reduceIte] at hdvd
        exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hne
    rw [hnone]; exact ⟨hp1, hst⟩

/-- After `m + 1` phases starting from `0 < st.mat p p < 2 ^ m`, `snfPivotLoop` always establishes
`PrefixDiag (p.val + 1)`. -/
private theorem snfPivotLoop_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p : Fin t) :
    let N := ∏ i : Fin t, K i
    let k := Nat.log 2 N + 1
    ∀ (m : ℕ) (st : SNFState K L hK),
      SNFInv st → PrefixDiag p.val st →
      0 < st.mat p p → st.mat p p < 2 ^ m →
      SNFInv (snfPivotLoop p (2 * k + 2) (m + 1) st) ∧
      PrefixDiag (p.val + 1) (snfPivotLoop p (2 * k + 2) (m + 1) st) := by
  dsimp only
  set N : ℕ := ∏ i : Fin t, K i
  set k : ℕ := Nat.log 2 N + 1
  intro m
  induction m with
  | zero =>
    intro st _ _ hpos hlt
    have hlt1 : st.mat p p < 1 := by simpa using hlt
    omega
  | succ m ih =>
    intro st hst hp hpos hlt
    unfold snfPivotLoop
    obtain ⟨hinv1, hp1, hcase⟩ := snfPivotPhase_spec p hst hp
    set st₁ := snfPivotPhase p (2 * k + 2) st
    rcases hcase with hdone | ⟨hwas0, _⟩ | ⟨hnow_pos, hhalf⟩
    · suffices hpres : ∀ (j : ℕ) (s : SNFState K L hK),
          SNFInv s → PrefixDiag (p.val + 1) s →
          SNFInv (snfPivotLoop p (2 * k + 2) j s) ∧
          PrefixDiag (p.val + 1) (snfPivotLoop p (2 * k + 2) j s) from
        hpres (m + 1) st₁ hinv1 hdone
      intro j
      induction j with
      | zero => intro s hs hp'; exact ⟨hs, hp'⟩
      | succ j ihj =>
        intro s hs hp'
        unfold snfPivotLoop
        obtain ⟨hp'', hs''⟩ := snfPivotPhase_fixed p (2 * k + 2) hs hp'
        exact ihj _ hs'' hp''
    · omega
    · have hlt_m : st₁.mat p p < 2 ^ m := by
        rw [pow_succ] at hlt; omega
      exact ih st₁ hinv1 hp1 hnow_pos hlt_m

/-- Full deterministic modular Smith Normal Form on `MonomialGroup K L hK`. -/
@[expose]
def snfRun {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    SNFState K L hK :=
  let N := ∏ i : Fin t, K i
  let k := Nat.log 2 N + 1
  (List.finRange t).foldl (fun st p => snfPivotLoop p (2 * k + 2) (k + 2) st) (initSNF K L hK)

/-- Full invariant & diagonalization theorem for `snfRun`. -/
theorem snfRun_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    SNFInv (snfRun K L hK) ∧ PrefixDiag t (snfRun K L hK) := by
  set N : ℕ := ∏ i : Fin t, K i
  set k : ℕ := Nat.log 2 N + 1
  have hlt2k : ∀ x < N, x < 2 ^ k := fun x hx =>
    lt_trans hx (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  have hpivot : ∀ (p : Fin t) (st : SNFState K L hK),
      SNFInv st → PrefixDiag p.val st →
      SNFInv (snfPivotLoop p (2 * k + 2) (k + 2) st) ∧
      PrefixDiag (p.val + 1) (snfPivotLoop p (2 * k + 2) (k + 2) st) := by
    intro p st hst hp
    rw [show k + 2 = (k + 1) + 1 by omega]
    unfold snfPivotLoop
    obtain ⟨hinv1, hp1, hcase⟩ := snfPivotPhase_spec p hst hp
    set st₁ := snfPivotPhase p (2 * k + 2) st
    rcases hcase with hdone | ⟨_, hnow_pos⟩ | ⟨hnow_pos, _⟩
    · suffices hpres : ∀ (j : ℕ) (s : SNFState K L hK),
          SNFInv s → PrefixDiag (p.val + 1) s →
          SNFInv (snfPivotLoop p (2 * k + 2) j s) ∧
          PrefixDiag (p.val + 1) (snfPivotLoop p (2 * k + 2) j s) from
        hpres (k + 1) st₁ hinv1 hdone
      intro j
      induction j with
      | zero => intro s hs hp'; exact ⟨hs, hp'⟩
      | succ j ihj =>
        intro s hs hp'
        unfold snfPivotLoop
        obtain ⟨hp'', hs''⟩ := snfPivotPhase_fixed p (2 * k + 2) hs hp'
        exact ihj _ hs'' hp''
    · exact snfPivotLoop_spec p k st₁ hinv1 hp1 hnow_pos (hlt2k _ (hinv1.1 p p))
    · exact snfPivotLoop_spec p k st₁ hinv1 hp1 hnow_pos (hlt2k _ (hinv1.1 p p))
  -- Fold over List.finRange t: after prefix of length j, PrefixDiag j holds.
  suffices hfold : ∀ (j : ℕ) (hj : j ≤ t),
      let st := ((List.finRange t).take j).foldl
        (fun s p => snfPivotLoop p (2 * k + 2) (k + 2) s) (initSNF K L hK)
      SNFInv st ∧ PrefixDiag j st by
    have h := hfold t le_rfl
    simpa only [snfRun, List.take_of_length_le (by simp : (List.finRange t).length ≤ t)] using h
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨initSNF_inv K L hK, ?_⟩
    exact ⟨fun _ _ h => by omega, fun _ h => by omega,
      fun _ _ h => by omega, fun _ _ _ h => by omega⟩
  | succ j ih =>
    intro hj
    have hj_lt : j < t := by omega
    have htake : (List.finRange t).take (j + 1) = (List.finRange t).take j ++ [⟨j, hj_lt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    obtain ⟨hinv_j, hp_j⟩ := ih (by omega)
    dsimp only
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hpivot ⟨j, hj_lt⟩ _ hinv_j hp_j

/-! ### Extraction of Invariant Factors and Canonical Isomorphism (`Lemma \ref{ConBasis}`) -/

/-- Effective diagonal order of generator `i` after `snfRun` (`0` represents `N = ∏ K`). -/
@[expose]
def snfEffDiag {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (i : Fin t) : ℕ :=
  let d := (snfRun K L hK).mat i i
  if d = 0 then ∏ j : Fin t, K j else d

/-- Characterization of `snfEffDiag`. -/
theorem snfEffDiag_eq {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (i : Fin t) :
    snfEffDiag K L hK i =
      if (snfRun K L hK).mat i i = 0 then ∏ j : Fin t, K j else (snfRun K L hK).mat i i := rfl

/-- List of nontrivial indices (`2 ≤ snfEffDiag i`) in ascending order. -/
@[expose]
def snfActiveIndices {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    List (Fin t) :=
  (List.finRange t).filter fun i => decide (2 ≤ snfEffDiag K L hK i)

/-- Filter characterization of `snfActiveIndices`. -/
theorem snfActiveIndices_eq {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    snfActiveIndices K L hK =
      (List.finRange t).filter fun i => decide (2 ≤ snfEffDiag K L hK i) := rfl

/-- Rank `r ≤ t` of `MonomialGroup K L hK` computed by modular SNF. -/
@[expose]
def snfRank {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) : ℕ :=
  (snfActiveIndices K L hK).length

/-- Invariant factors `m : Fin (snfRank K L hK) → ℕ` (`2 ≤ m i`, `m i ∣ m j` for `i ≤ j`). -/
@[expose]
def snfFactors {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (i : Fin (snfRank K L hK)) : ℕ :=
  snfEffDiag K L hK ((snfActiveIndices K L hK)[i.val]'i.isLt)

/-- Canonical basis elements `y : Fin (snfRank K L hK) → MonomialGroup K L hK`. -/
@[expose]
def snfBasis {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (i : Fin (snfRank K L hK)) : MonomialGroup K L hK :=
  (snfRun K L hK).basis ((snfActiveIndices K L hK)[i.val]'i.isLt)

/-- Every extracted invariant factor satisfies `2 ≤ snfFactors K L hK i`. -/
theorem snfFactors_ge_two {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (i : Fin (snfRank K L hK)) : 2 ≤ snfFactors K L hK i := by
  have hmem : (snfActiveIndices K L hK)[i.val]'i.isLt ∈ snfActiveIndices K L hK :=
    List.getElem_mem _
  have hf := (List.mem_filter.mp hmem).2
  simpa [snfFactors] using hf

/-- Extracted invariant factors satisfy the divisibility chain `m i ∣ m j` for `i ≤ j`. -/
theorem snfFactors_dvd {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (i j : Fin (snfRank K L hK)) (hij : i.val ≤ j.val) :
    snfFactors K L hK i ∣ snfFactors K L hK j := by
  have hpair : (snfActiveIndices K L hK).Pairwise (fun a b : Fin t => a.val < b.val) := by
    unfold snfActiveIndices
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp [hab]
  have hle_val : ((snfActiveIndices K L hK)[i.val]'i.isLt).val ≤
      ((snfActiveIndices K L hK)[j.val]'j.isLt).val := by
    rcases Nat.eq_or_lt_of_le hij with heq | hlt
    · have : i = j := Fin.ext heq; subst this; exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hpair) i.val j.val i.isLt j.isLt hlt)
  have hdiag := (snfRun_spec K L hK).2.2.2.1
  exact hdiag _ _ (Fin.isLt _) (Fin.isLt _) hle_val

/-- **Canonical Isomorphism (`Lemma \ref{ConBasis}`, `main.tex:190-194`)**:
`MonomialGroup K L hK ≃* ∀ i : Fin (snfRank K L hK), Multiplicative (ZMod (snfFactors K L hK i))`,
mapping the `i`-th standard basis vector back to `snfBasis K L hK i`. -/
noncomputable def snfMulEquiv {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) :
    MonomialGroup K L hK ≃*
      (∀ i : Fin (snfRank K L hK), Multiplicative (ZMod (snfFactors K L hK i))) := by
  classical
  let _ : ∀ i : Fin (snfRank K L hK), NeZero (snfFactors K L hK i) := fun i =>
    ⟨by have := snfFactors_ge_two K L hK i; omega⟩
  obtain ⟨hinv, hdiag⟩ := snfRun_spec K L hK
  set st := snfRun K L hK
  set N : ℕ := ∏ i : Fin t, K i
  have hN_pos : 0 < N := prod_K_pos K hK
  -- Every basis j satisfies st.basis j ^ snfEffDiag j = 1.
  have hpow_eff : ∀ j : Fin t, st.basis j ^ snfEffDiag K L hK j = 1 := by
    intro j
    rw [← zpow_natCast, ← evalBasis_single, hinv.2.2]
    dsimp only [snfEffDiag]
    change Pi.single j ((if st.mat j j = 0 then N else st.mat j j : ℕ) : ℤ) ∈
      rowSpan st.mat ⊔ nSpan t N
    by_cases h0 : st.mat j j = 0
    · simp only [h0, ↓reduceIte]
      exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨j, rfl⟩))
    · simp only [h0, ↓reduceIte]
      have hrow : (fun c : Fin t => (st.mat j c : ℤ)) = Pi.single j (st.mat j j : ℤ) := by
        ext c; by_cases hcj : c = j
        · subst c; simp
        · simp [hdiag.1 j c (Or.inl j.isLt) (fun h => hcj h.symm), Pi.single_eq_of_ne hcj]
      rw [← hrow]
      exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨j, rfl⟩))
  -- Exact kernel characterization on diagonal st.mat: v ∈ rowSpan st.mat ⊔ nSpan t N iff
  -- ∀ j, (snfEffDiag j : ℤ) ∣ v j.
  have hker_iff : ∀ v : Fin t → ℤ,
      v ∈ rowSpan st.mat ⊔ nSpan t N ↔ ∀ j : Fin t, (snfEffDiag K L hK j : ℤ) ∣ v j := by
    intro v
    constructor
    · intro hv
      have hle : rowSpan st.mat ⊔ nSpan t N ≤
          { carrier := { w : Fin t → ℤ | ∀ j : Fin t, (snfEffDiag K L hK j : ℤ) ∣ w j }
            zero_mem' := fun _ => dvd_zero _
            add_mem' := fun hx hy j => dvd_add (hx j) (hy j)
            neg_mem' := fun hx j => dvd_neg.mpr (hx j) } := by
        refine sup_le ?_ ?_
        · rw [rowSpan_eq_closure, AddSubgroup.closure_le]
          rintro _ ⟨i, rfl⟩ j
          by_cases hji : j = i
          · subst hji
            change ((if st.mat j j = 0 then N else st.mat j j : ℕ) : ℤ) ∣ (st.mat j j : ℤ)
            by_cases h0 : st.mat j j = 0
            · simp [h0]
            · simp only [h0, ↓reduceIte]; exact dvd_refl _
          · simp [hdiag.1 i j (Or.inl i.isLt) (Ne.symm hji)]
        · rw [nSpan_eq_closure, AddSubgroup.closure_le]
          rintro _ ⟨i, rfl⟩ j
          by_cases hji : j = i
          · subst hji
            simp only [Pi.single_eq_same]
            exact Int.ofNat_dvd.mpr (hdiag.2.1 j j.isLt)
          · simp [Pi.single_eq_of_ne hji]
      exact hle hv
    · intro hdvd
      have hsum : v = ∑ j : Fin t,
          (v j / (snfEffDiag K L hK j : ℤ)) • Pi.single j (snfEffDiag K L hK j : ℤ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same]
          have hpos_j : 0 < snfEffDiag K L hK j := by
            dsimp only [snfEffDiag]; split_ifs with h0
            · exact hN_pos
            · exact Nat.pos_of_ne_zero h0
          obtain ⟨q, hq⟩ := hdvd j
          have hne0 : (snfEffDiag K L hK j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos_j)
          rw [hq, Int.mul_ediv_cancel_left q hne0, mul_comm]
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum]
      refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ?_ _
      change Pi.single j ((if st.mat j j = 0 then N else st.mat j j : ℕ) : ℤ) ∈
        rowSpan st.mat ⊔ nSpan t N
      by_cases h0 : st.mat j j = 0
      · simp only [h0, ↓reduceIte]
        exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨j, rfl⟩))
      · simp only [h0, ↓reduceIte]
        have hrow : (fun c : Fin t => (st.mat j c : ℤ)) = Pi.single j (st.mat j j : ℤ) := by
          ext c; by_cases hcj : c = j
          · subst c; simp
          · simp [hdiag.1 j c (Or.inl j.isLt) (fun h => hcj h.symm), Pi.single_eq_of_ne hcj]
        rw [← hrow]
        exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨j, rfl⟩))
  -- Construct homomorphism ψ : (Π i, Multiplicative (ZMod (snfFactors i))) →* MonomialGroup K L hK.
  let ψ : (∀ i : Fin (snfRank K L hK), Multiplicative (ZMod (snfFactors K L hK i))) →*
      MonomialGroup K L hK :=
    { toFun := fun x => ∏ i : Fin (snfRank K L hK),
        snfBasis K L hK i ^ (Multiplicative.toAdd (x i)).val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]
        have hmod : (Multiplicative.toAdd ((x * y) i)).val ≡
            (Multiplicative.toAdd (x i)).val + (Multiplicative.toAdd (y i)).val
              [MOD snfFactors K L hK i] := by
          have hcast : ((Multiplicative.toAdd ((x * y) i)).val : ZMod (snfFactors K L hK i)) =
              (((Multiplicative.toAdd (x i)).val + (Multiplicative.toAdd (y i)).val : ℕ) :
                ZMod (snfFactors K L hK i)) := by
            push_cast
            simp only [Pi.mul_apply, toAdd_mul, ZMod.natCast_zmod_val]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        have hpow_mod : ∀ a : ℕ, snfBasis K L hK i ^ a =
            snfBasis K L hK i ^ (a % snfFactors K L hK i) := by
          intro a
          conv_lhs => rw [← Nat.div_add_mod a (snfFactors K L hK i)]
          rw [pow_add, pow_mul, snfBasis, snfFactors, hpow_eff, one_pow, one_mul]
        rw [hpow_mod, hpow_mod (_ + _), hmod] }
  -- Prove ψ is bijective!
  have hnodup : (snfActiveIndices K L hK).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange t)
  have hinj_idx : Function.Injective (fun i : Fin (snfRank K L hK) =>
      (snfActiveIndices K L hK)[i.val]'i.isLt) := by
    intro i₁ i₂ hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    let v : Fin t → ℤ := fun j =>
      if h : ∃ i : Fin (snfRank K L hK), (snfActiveIndices K L hK)[i.val]'i.isLt = j then
        ((Multiplicative.toAdd (x h.choose)).val : ℤ)
      else 0
    have heval_v : evalBasis st.basis v = ψ x := by
      simp only [evalBasis_eq, ψ, MonoidHom.coe_mk, OneHom.coe_mk]
      let activeSet : Finset (Fin t) :=
        Finset.univ.image fun i : Fin (snfRank K L hK) => (snfActiveIndices K L hK)[i.val]'i.isLt
      have hrest : ∀ j : Fin t, j ∉ activeSet → st.basis j ^ v j = 1 := by
        intro j hj
        have hnot : ¬ ∃ i : Fin (snfRank K L hK), (snfActiveIndices K L hK)[i.val]'i.isLt = j := by
          rintro ⟨i, rfl⟩
          exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [v, hnot]
      rw [← Finset.prod_subset (Finset.subset_univ activeSet) (fun j _ hj => hrest j hj),
        Finset.prod_image (fun i₁ _ i₂ _ h => hinj_idx h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hex : ∃ i' : Fin (snfRank K L hK),
          (snfActiveIndices K L hK)[i'.val]'i'.isLt = (snfActiveIndices K L hK)[i.val]'i.isLt :=
        ⟨i, rfl⟩
      have hch : hex.choose = i := hinj_idx hex.choose_spec
      simp only [v, hex, ↓reduceDIte, zpow_natCast, snfBasis]; rw [hch]
    rw [← heval_v, hinv.2.2, hker_iff] at hx
    ext i
    apply Multiplicative.toAdd.injective
    have hi := hx ((snfActiveIndices K L hK)[i.val]'i.isLt)
    have hex : ∃ i' : Fin (snfRank K L hK),
        (snfActiveIndices K L hK)[i'.val]'i'.isLt = (snfActiveIndices K L hK)[i.val]'i.isLt :=
      ⟨i, rfl⟩
    have hch : hex.choose = i := hinj_idx hex.choose_spec
    simp only [v, hex, ↓reduceDIte] at hi; rw [hch] at hi
    have hdvd_nat : snfFactors K L hK i ∣ (Multiplicative.toAdd (x i)).val :=
      Int.ofNat_dvd.mp (by simpa only [snfFactors] using hi)
    have hlt_val : (Multiplicative.toAdd (x i)).val < snfFactors K L hK i := ZMod.val_lt _
    have hval0 : (Multiplicative.toAdd (x i)).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_val
    exact (ZMod.val_eq_zero _).mp hval0
  have hψ_surj : Function.Surjective ψ := by
    intro g
    obtain ⟨v, rfl⟩ := hinv.2.1 g
    let x : ∀ i : Fin (snfRank K L hK), Multiplicative (ZMod (snfFactors K L hK i)) :=
      fun i => Multiplicative.ofAdd ((v ((snfActiveIndices K L hK)[i.val]'i.isLt) : ℤ) :
        ZMod (snfFactors K L hK i))
    refine ⟨x, ?_⟩
    -- Show ψ x = evalBasis st.basis v by comparing coordinate-wise powers!
    let activeSet : Finset (Fin t) :=
      Finset.univ.image fun i : Fin (snfRank K L hK) => (snfActiveIndices K L hK)[i.val]'i.isLt
    have hrest : ∀ j : Fin t, j ∉ activeSet → st.basis j ^ v j = 1 := by
      intro j hj
      have hle1 : snfEffDiag K L hK j ≤ 1 := by
        by_contra hge2
        have hmem : j ∈ snfActiveIndices K L hK := by
          unfold snfActiveIndices
          rw [List.mem_filter]
          exact ⟨List.mem_finRange j, by simp; omega⟩
        obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hmem
        exact hj (Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, hEq⟩)
      have hpos_j : 0 < snfEffDiag K L hK j := by
        dsimp only [snfEffDiag]; split_ifs with h0
        · exact hN_pos
        · exact Nat.pos_of_ne_zero h0
      have h1 : snfEffDiag K L hK j = 1 := by omega
      have hb1 : st.basis j = 1 := by simpa [h1] using hpow_eff j
      rw [hb1, one_zpow]
    simp only [evalBasis_eq, ψ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← Finset.prod_subset (Finset.subset_univ activeSet) (fun j _ hj => hrest j hj),
      Finset.prod_image (fun i₁ _ i₂ _ h => hinj_idx h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    set idx := (snfActiveIndices K L hK)[i.val]'i.isLt
    have hdiff :
        ((Multiplicative.toAdd (x i)).val : ℤ) ≡ v idx [ZMOD (snfFactors K L hK i : ℤ)] := by
      have hcast : (((Multiplicative.toAdd (x i)).val : ℤ) : ZMod (snfFactors K L hK i)) =
          (v idx : ZMod (snfFactors K L hK i)) := by
        simp only [x, toAdd_ofAdd, Int.cast_natCast, ZMod.natCast_zmod_val, idx]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hdiff.symm
    have heq_z : ((Multiplicative.toAdd (x i)).val : ℤ) =
        v idx + (snfFactors K L hK i : ℤ) * q := by linarith
    rw [← zpow_natCast, heq_z, zpow_add, zpow_mul, zpow_natCast, snfBasis, snfFactors, hpow_eff,
      one_zpow, mul_one]
  exact (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

/-- `snfMulEquiv` maps each computed basis generator `snfBasis K L hK i` to the `i`-th standard
unit generator of `∀ j, Multiplicative (ZMod (snfFactors K L hK j))`. -/
theorem snfMulEquiv_snfBasis {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) (i : Fin (snfRank K L hK)) :
    snfMulEquiv K L hK (snfBasis K L hK i) =
      let _ : ∀ j, NeZero (snfFactors K L hK j) :=
        fun j => ⟨by have := snfFactors_ge_two K L hK j; omega⟩
      Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (snfFactors K L hK i))) := by
  classical
  let _ : ∀ j : Fin (snfRank K L hK), NeZero (snfFactors K L hK j) := fun j =>
    ⟨by have := snfFactors_ge_two K L hK j; omega⟩
  apply (snfMulEquiv K L hK).symm.injective
  rw [MulEquiv.symm_apply_apply]
  change snfBasis K L hK i =
    ∏ j : Fin (snfRank K L hK), snfBasis K L hK j ^
      (Multiplicative.toAdd
        ((Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (snfFactors K L hK i))) :
          ∀ j, Multiplicative (ZMod (snfFactors K L hK j))) j)).val
  rw [Finset.prod_eq_single i]
  · simp only [Pi.mulSingle_eq_same, toAdd_ofAdd]
    have hge2 := snfFactors_ge_two K L hK i
    let _ : Fact (1 < snfFactors K L hK i) := ⟨by omega⟩
    rw [ZMod.val_one, pow_one]
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### Structure Theorem for Any Finite Abelian Group (via `snfMulEquiv`) -/

/-- Every finite abelian group `B` has a monomial presentation `MonomialGroup K L hK ≃* B`
(and hence an invariant-factor decomposition via `snfMulEquiv`). -/
theorem exists_monomialGroup_equiv {B : Type*} [Finite B] [CommGroup B] :
    ∃ (t : ℕ) (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i),
      Nonempty (MonomialGroup K L hK ≃* B) := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  -- Strong induction on the index [B : H] of a subgroup H ≤ B already represented by a
  -- MonomialGroup K L hK.
  suffices hstep : ∀ (idx : ℕ) (H : Subgroup B),
      Nat.card B / Nat.card H = idx →
      (∃ (t : ℕ) (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i),
        Nonempty (MonomialGroup K L hK ≃* H)) →
      ∃ (t : ℕ) (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i),
        Nonempty (MonomialGroup K L hK ≃* B) by
    refine hstep (Nat.card B / Nat.card (⊥ : Subgroup B)) ⊥ rfl ?_
    refine ⟨0, Fin.elim0, fun i _ => Fin.elim0 i, fun i => Fin.elim0 i, ⟨?_⟩⟩
    exact
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun x => by ext i; exact Fin.elim0 i
        right_inv := fun x => by
          ext; exact (Subgroup.mem_bot.mp x.property).symm
        map_mul' := fun _ _ => (mul_one 1).symm }
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro H hidx ⟨t, K, L, hK, ⟨eH⟩⟩
    by_cases htop : H = ⊤
    · refine ⟨t, K, L, hK, ⟨eH.trans ?_⟩⟩
      exact
        { toFun := Subtype.val
          invFun := fun x => ⟨x, htop.symm ▸ Subgroup.mem_top x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
    · have hex : ∃ g : B, g ∉ H := by
        by_contra hall; push Not at hall
        exact htop (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨g, hg⟩ := hex
      -- Smallest k ≥ 1 with g ^ k ∈ H (actually k ≥ 2 since g ∉ H).
      have hne : { k : ℕ | 0 < k ∧ g ^ k ∈ H }.Nonempty :=
        ⟨Fintype.card B, Fintype.card_pos_iff.mpr ⟨1⟩, by rw [pow_card_eq_one]; exact H.one_mem⟩
      set k : ℕ := Nat.find hne
      obtain ⟨hk_pos, hgk_mem⟩ := Nat.find_spec hne
      change 0 < k at hk_pos
      change g ^ k ∈ H at hgk_mem
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hgk_mem
        exact hg hgk_mem
      have hmin : ∀ r : ℕ, 0 < r → r < k → g ^ r ∉ H := fun r hr hlt hmem =>
        Nat.find_min hne hlt ⟨hr, hmem⟩
      -- Read coordinates of g ^ k in MonomialGroup K L hK via eH.symm!
      let x₀ : MonomialGroup K L hK := eH.symm ⟨g ^ k, hgk_mem⟩
      let K' : Fin (t + 1) → ℕ := Fin.snoc K k
      have hK' : ∀ i : Fin (t + 1), 0 < K' i := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [K', Fin.snoc_last]; exact hk_pos
        · simp [K', hK j]
      let L' : Fin (t + 1) → Fin (t + 1) → ℕ := fun i j =>
        if hi : i.val < t then
          if hj : j.val < t then L ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else
          if hj : j.val < t then (x₀.exp ⟨j.val, hj⟩).val else 0
      let a' : Fin (t + 1) → B :=
        Fin.snoc (fun j : Fin t => (eH (monomialGen K L hK j)).val) g
      let H' : Subgroup B := Subgroup.closure (Set.insert g (H : Set B))
      have ha'_mem : ∀ i : Fin (t + 1), a' i ∈ H' := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [a', Fin.snoc_last]
          exact Subgroup.subset_closure (Set.mem_insert g _)
        · simp only [a', Fin.snoc_castSucc]
          exact Subgroup.subset_closure
            (Set.mem_insert_of_mem g (eH (monomialGen K L hK j)).property)
      let aH' : Fin (t + 1) → H' := fun i => ⟨a' i, ha'_mem i⟩
      have hrel' : ∀ i : Fin (t + 1),
          aH' i ^ K' i = ∏ j ∈ Finset.univ.filter (fun j : Fin (t + 1) => j < i),
            aH' j ^ L' i j := by
        intro i
        apply Subtype.ext
        push_cast
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · simp only [aH', a', K', Fin.snoc_last]
          have hfilt : (Finset.univ.filter fun j : Fin (t + 1) => j < Fin.last t) =
              Finset.univ.image Fin.castSucc := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_image]
            constructor
            · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
            · rintro ⟨j₀, rfl⟩; exact j₀.isLt
          rw [hfilt, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
          symm
          trans (∏ j₀ : Fin t, H.subtype (eH (monomialGen K L hK j₀ ^ (x₀.exp j₀).val)))
          · exact Finset.prod_congr rfl fun j₀ _ => by
              simp [L', j₀.isLt, map_pow]
          rw [← map_prod, ← map_prod]
          have hprod_x0 : (∏ j₀ : Fin t, monomialGen K L hK j₀ ^ (x₀.exp j₀).val) = x₀ := by
            have h := prod_monomialGen_zpow K L hK x₀.toIntVec
            simpa only [monomialGroup_toIntVec_apply, zpow_natCast, reduce_toIntVec] using h
          rw [hprod_x0]
          exact congrArg Subtype.val (eH.apply_symm_apply ⟨g ^ k, hgk_mem⟩)
        · simp only [aH', a', K', Fin.snoc_castSucc]
          have hfilt : (Finset.univ.filter fun j : Fin (t + 1) => j < i₀.castSucc) =
              (Finset.univ.filter fun j₀ : Fin t => j₀ < i₀).image Fin.castSucc := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_image]
            constructor
            · intro hj
              have hlt : j.val < i₀.val := hj
              exact ⟨⟨j.val, lt_trans hlt i₀.isLt⟩, hlt, rfl⟩
            · rintro ⟨j₀, hj₀, rfl⟩; exact hj₀
          rw [hfilt, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
          symm
          trans (∏ j₀ ∈ Finset.univ.filter fun j₀ : Fin t => j₀ < i₀,
              H.subtype (eH (monomialGen K L hK j₀ ^ L i₀ j₀)))
          · exact Finset.prod_congr rfl fun j₀ _ => by
              simp [L', i₀.isLt, j₀.isLt, map_pow]
          rw [← map_prod, ← map_prod]
          symm
          change (H.subtype (eH (monomialGen K L hK i₀)) ^ K i₀) = _
          rw [← map_pow, ← map_pow]
          exact congrArg (fun z => (eH z).val) (monomialGen_relation K L hK i₀)
      let φ : MonomialGroup K' L' hK' →* H' := evalHom K' L' hK' aH' hrel'
      -- Show φ is bijective (H' has elements g^r * h for 0 ≤ r < k and h ∈ H, pairwise distinct!).
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        intro x hx
        have hval1 : (φ x).val = 1 := congrArg Subtype.val hx
        rw [evalHom_apply, Fin.prod_univ_castSucc] at hval1
        push_cast at hval1
        simp only [aH', a', Fin.snoc_castSucc, Fin.snoc_last] at hval1
        have hhead_mem : (∏ j : Fin t, (eH (monomialGen K L hK j)).val ^ (x.exp j.castSucc).val) ∈
            H := Subgroup.prod_mem H fun j _ => Subgroup.pow_mem H (eH _).property _
        have hgk_in : g ^ (x.exp (Fin.last t)).val ∈ H := by
          have hinv : g ^ (x.exp (Fin.last t)).val =
              (∏ j : Fin t, (eH (monomialGen K L hK j)).val ^ (x.exp j.castSucc).val)⁻¹ :=
            eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at hval1)
          rw [hinv]; exact H.inv_mem hhead_mem
        have hlast0 : (x.exp (Fin.last t)).val = 0 := by
          by_contra hne0
          have hlt : (x.exp (Fin.last t)).val < k := by
            simpa [K'] using (x.exp (Fin.last t)).isLt
          exact hmin _ (Nat.pos_of_ne_zero hne0) hlt hgk_in
        rw [hlast0, pow_zero, mul_one] at hval1
        let y : MonomialGroup K L hK :=
          ⟨fun j => ⟨(x.exp j.castSucc).val, by simpa [K'] using (x.exp j.castSucc).isLt⟩⟩
        have hy_prod : (∏ j : Fin t, monomialGen K L hK j ^ (y.exp j).val) = y := by
          have h := prod_monomialGen_zpow K L hK y.toIntVec
          simpa only [monomialGroup_toIntVec_apply, zpow_natCast, reduce_toIntVec] using h
        have hey : eH y = 1 := by
          apply Subtype.ext
          rw [← hy_prod, map_prod]
          simpa [y, Subgroup.coe_prod, map_pow] using hval1
        have hy1 : y = 1 := (map_eq_one_iff eH eH.injective).mp hey
        ext i
        have hone_exp : ∀ {s : ℕ} (Ks : Fin s → ℕ) (Ls : Fin s → Fin s → ℕ)
            (hKs : ∀ j, 0 < Ks j) (j : Fin s), ((1 : MonomialGroup Ks Ls hKs).exp j).val = 0 := by
          intro s Ks Ls hKs j
          let z0 : MonomialGroup Ks Ls hKs := ⟨fun m => ⟨0, hKs m⟩⟩
          have hz0 : z0.toIntVec = 0 := by
            ext m; simp [monomialGroup_toIntVec_apply, z0]
          have h1z : (1 : MonomialGroup Ks Ls hKs) = z0 := by
            rw [monomialGroup_one, ← hz0, reduce_toIntVec]
          rw [h1z]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hlast0.trans (hone_exp K' L' hK' (Fin.last t)).symm
        · have hyj : (y.exp j).val = 0 := by rw [hy1, hone_exp K L hK j]
          exact hyj.trans (hone_exp K' L' hK' j.castSucc).symm
      have hφ_surj : Function.Surjective φ := by
        intro z
        have hmem_range : z.val ∈ (φ.range.map H'.subtype) := by
          have hsub : H' ≤ φ.range.map H'.subtype := by
            rw [Subgroup.closure_le]
            rintro b (rfl | hb)
            · refine ⟨aH' (Fin.last t), ⟨monomialGen K' L' hK' (Fin.last t), ?_⟩,
                by simp [aH', a']⟩
              exact evalHom_monomialGen K' L' hK' aH' hrel' (Fin.last t)
            · let xH := eH.symm ⟨b, hb⟩
              let x' : MonomialGroup K' L' hK' :=
                ⟨Fin.snoc (fun j => ⟨(xH.exp j).val, by simp [K']⟩)
                  ⟨0, by simp only [K', Fin.snoc_last]; exact hk_pos⟩⟩
              refine ⟨φ x', ⟨x', rfl⟩, ?_⟩
              change (φ x').val = b
              rw [evalHom_apply, Fin.prod_univ_castSucc]
              push_cast
              simp only [x', aH', a', Fin.snoc_castSucc, Fin.snoc_last, pow_zero, mul_one]
              trans (∏ j : Fin t, H.subtype (eH (monomialGen K L hK j ^ (xH.exp j).val)))
              · exact Finset.prod_congr rfl fun j _ => by simp [map_pow]
              rw [← map_prod, ← map_prod]
              have hprod : (∏ j : Fin t, monomialGen K L hK j ^ (xH.exp j).val) = xH := by
                have h := prod_monomialGen_zpow K L hK xH.toIntVec
                simpa only [monomialGroup_toIntVec_apply, zpow_natCast, reduce_toIntVec] using h
              rw [hprod]
              exact congrArg Subtype.val (eH.apply_symm_apply ⟨b, hb⟩)
          exact hsub z.property
        obtain ⟨y, ⟨x, rfl⟩, hyz⟩ := hmem_range
        exact ⟨x, Subtype.ext hyz⟩
      let eH' : MonomialGroup K' L' hK' ≃* H' := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
      have hcardH : Nat.card H = ∏ i : Fin t, K i := by
        rw [← Nat.card_congr eH.toEquiv, Nat.card_eq_fintype_card, card_monomialGroup]
      have hcardH' : Nat.card H' = Nat.card H * k := by
        rw [← Nat.card_congr eH'.toEquiv, Nat.card_eq_fintype_card, card_monomialGroup,
          Fin.prod_univ_castSucc, hcardH]
        simp [K']
      have hidx_lt : Nat.card B / Nat.card H' < idx := by
        rw [← hidx, hcardH', ← Nat.div_div_eq_div_mul]
        have hpos_idx : 0 < Nat.card B / Nat.card H := by
          have hdvd : Nat.card H ∣ Nat.card B := Subgroup.card_subgroup_dvd_card H
          have hposH : 0 < Nat.card H := by
            rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨1⟩
          have hposB : 0 < Nat.card B := by
            rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨1⟩
          exact Nat.div_pos (Nat.le_of_dvd hposB hdvd) hposH
        exact Nat.div_lt_self hpos_idx (by omega)
      exact ih (Nat.card B / Nat.card H') hidx_lt H' rfl ⟨t + 1, K', L', hK', ⟨eH'⟩⟩

/-- **Invariant-Factor Decomposition for Any Finite Abelian Group** (derived directly from
`snfMulEquiv`, zero `CategoryTheory` dependencies): every finite `CommGroup B` is isomorphic to
`∀ i : Fin r, Multiplicative (ZMod (m i))` with `2 ≤ m i` and `m i ∣ m j` for `i ≤ j`. -/
theorem commGroup_equiv_prod_zmod_of_finite (B : Type*) [Finite B] [CommGroup B] :
    ∃ (r : ℕ) (m : Fin r → ℕ),
      (∀ i : Fin r, 2 ≤ m i) ∧
      (∀ i j : Fin r, i.val ≤ j.val → m i ∣ m j) ∧
      Nonempty (B ≃* ∀ i : Fin r, Multiplicative (ZMod (m i))) := by
  obtain ⟨t, K, L, hK, ⟨e⟩⟩ := exists_monomialGroup_equiv (B := B)
  exact ⟨snfRank K L hK, snfFactors K L hK, snfFactors_ge_two K L hK, snfFactors_dvd K L hK,
    ⟨e.symm.trans (snfMulEquiv K L hK)⟩⟩

end Papers.arxiv_2606_23162
