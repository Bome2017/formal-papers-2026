module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Hylock, Matthew C. Lettington, Karl
   Michael Schmidt, "On c-polynomial factorisations", arXiv:2609.38567,
   https://arxiv.org/abs/2609.38567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PrecisePathColoring
public import PaperLib.NumberTheory.ArithmeticFunction.NontrivialDivisor

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.ChainOfFn

/-!
# Joint Ordered Factorisations and Path-Coloring Stratification

This module formalizes Section 1, Definitions 3 and 4 of Hylock, Lettington, and Schmidt
(`arXiv:2609.38567`, `cPFJOF_arXiv.tex`), defining joint ordered factorisations of an $m$-tuple
$(n_1, \dots, n_m)$, $m$-part joint ordered factorisations arising from an integer $n > 1$, total
joint ordered factorisations arising from $n$, and part-unlabeled equivalence classes modulo
permutations of $\{1, \dots, m\}$, together with the length-stratified bijection to surjective
proper path colorings and ordered non-trivial factorisations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_38567.IsTupleJOF`, `Papers.arxiv_2609_38567.IsIndexedTupleJOF`,
  `Papers.arxiv_2609_38567.TupleJOF`: joint ordered factorisations of $(n_1, \dots, n_m)$.
* `Papers.arxiv_2609_38567.IsMPartJOF`, `Papers.arxiv_2609_38567.isMPartJOF_iff`,
  `Papers.arxiv_2609_38567.MPartJOF`, `Papers.arxiv_2609_38567.AllJOF`: $m$-part and total
  joint ordered factorisations arising from $n > 1$.
* `Papers.arxiv_2609_38567.mPartJOFEquiv`, `Papers.arxiv_2609_38567.card_mPartJOF`:
  length-stratified bijection with surjective path colorings and ordered factorisations, and the
  resulting Stirling--MacMahon counting formula.
* `Papers.arxiv_2609_38567.UnlabeledMPartJOF`,
  `Papers.arxiv_2609_38567.factorial_mul_card_unlabeledMPartJOF`,
  `Papers.arxiv_2609_38567.card_unlabeledMPartJOF`: part-unlabeled $m$-part joint ordered
  factorisations modulo `Equiv.Perm (Fin m)`.

## Source correspondence

* Section 1, Definition 3 (`cPFJOF_arXiv.tex`, lines 167--178): `IsTupleJOF`, `IsIndexedTupleJOF`,
  `TupleJOF`.
* Section 1, Definition 4 (`cPFJOF_arXiv.tex`, lines 187--195): `IsMPartJOF`, `isMPartJOF_iff`,
  `MPartJOF`, `AllJOF`.
* Section 1, prime-factor multiplicity notation $\Omega(n) = \sum_{j=1}^{\omega(n)} \alpha_j$
  (`cPFJOF_arXiv.tex`, lines 196--201): `cardFactors_eq_sum_primeFactors`.
* Section 3, independent path-coloring / ordered-factorisation decomposition
  (`cPFJOF_arXiv.tex`, lines 408--421, 561--568): `mPartJOFEquiv`, `card_mPartJOF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38567

open scoped ArithmeticFunction.Omega

/-! ### Section 1: Prime-factor multiplicity notation and fiberwise list products -/

/-- For every natural number $n$, the total number of prime factors counted with multiplicity
satisfies $\Omega(n) = \sum_{p \in \mathcal{P}(n)} v_p(n)$. -/
theorem cardFactors_eq_sum_primeFactors (n : ℕ) :
    Ω n = ∑ p ∈ n.primeFactors, n.factorization p := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

/-- Partitioning a list `ps : List (Fin m × ℕ)` by its first coordinate multiplies the fiber
products to the full product of second coordinates. -/
theorem prod_filter_fst_map_snd {m : ℕ} (ps : List (Fin m × ℕ)) :
    ∏ j : Fin m, ((ps.filter (·.1 = j)).map Prod.snd).prod = (ps.map Prod.snd).prod := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨j₀, f⟩
    have hj₀ : (((j₀, f) :: tl).filter (·.1 = j₀) |>.map Prod.snd).prod =
        f * ((tl.filter (·.1 = j₀)).map Prod.snd).prod := by simp
    have hne : ∏ j ∈ Finset.univ.erase j₀,
          (((j₀, f) :: tl).filter (·.1 = j) |>.map Prod.snd).prod =
        ∏ j ∈ Finset.univ.erase j₀, ((tl.filter (·.1 = j)).map Prod.snd).prod :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne' : j₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hne']
    calc ∏ j : Fin m, (((j₀, f) :: tl).filter (·.1 = j) |>.map Prod.snd).prod
        = (((j₀, f) :: tl).filter (·.1 = j₀) |>.map Prod.snd).prod *
            ∏ j ∈ Finset.univ.erase j₀,
              (((j₀, f) :: tl).filter (·.1 = j) |>.map Prod.snd).prod :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
      _ = (f * ((tl.filter (·.1 = j₀)).map Prod.snd).prod) *
            ∏ j ∈ Finset.univ.erase j₀, ((tl.filter (·.1 = j)).map Prod.snd).prod := by
          rw [hj₀, hne]
      _ = f * ∏ j : Fin m, ((tl.filter (·.1 = j)).map Prod.snd).prod := by
          rw [mul_assoc, Finset.mul_prod_erase Finset.univ
            (fun j : Fin m ↦ ((tl.filter (·.1 = j)).map Prod.snd).prod) (Finset.mem_univ j₀)]
      _ = (((j₀, f) :: tl).map Prod.snd).prod := by rw [ih]; rfl

private lemma one_lt_list_prod_of_mem {l : List ℕ} (hall : ∀ x ∈ l, 1 < x) (hne : l ≠ []) :
    1 < l.prod := by
  rcases l with _ | ⟨x, tl⟩
  · exact absurd rfl hne
  · rw [List.prod_cons]
    have hx : 1 < x := hall x List.mem_cons_self
    have htl : 1 ≤ tl.prod := List.one_le_prod_of_one_le fun y hy ↦
      le_of_lt (hall y (List.mem_cons_of_mem x hy))
    calc 1 < x * 1 := by omega
      _ ≤ x * tl.prod := Nat.mul_le_mul_left x htl

private lemma isChain_ne_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {l : List α}, l.IsChain (· ≠ ·) → (l.map f).IsChain (· ≠ ·)
  | [], _ => List.IsChain.nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: tl, h => by
    rw [List.isChain_cons_cons] at h
    simp only [List.map_cons, List.isChain_cons_cons]
    exact ⟨fun heq ↦ h.1 (hf heq), isChain_ne_map_inj hf h.2⟩

/-! ### Section 1, Definitions 3 & 4: Joint ordered factorisations -/

/-- A list `ps : List (Fin m × ℕ)` of index-factor pairs $((j_1, f_1), \dots, (j_L, f_L))$ is a
joint ordered factorisation of `ntup : Fin m → ℕ` if every $n_j > 1$, $L \ge 1$, adjacent indices
are distinct ($j_l \neq j_{l - 1}$), every factor satisfies $f_l > 1$, and for each $j$ the product
of factors with index $j$ equals $n_j$. -/
def IsTupleJOF {m : ℕ} (ntup : Fin m → ℕ) (ps : List (Fin m × ℕ)) : Prop :=
  (∀ j : Fin m, 1 < ntup j) ∧
    1 ≤ ps.length ∧
    (ps.map Prod.fst).IsChain (· ≠ ·) ∧
    (∀ p ∈ ps, 1 < p.2) ∧
    (∀ j : Fin m, ((ps.filter (·.1 = j)).map Prod.snd).prod = ntup j)

lemma isTupleJOF_def {m : ℕ} (ntup : Fin m → ℕ) (ps : List (Fin m × ℕ)) :
    IsTupleJOF ntup ps ↔
      (∀ j : Fin m, 1 < ntup j) ∧
        1 ≤ ps.length ∧
        (ps.map Prod.fst).IsChain (· ≠ ·) ∧
        (∀ p ∈ ps, 1 < p.2) ∧
        (∀ j : Fin m, ((ps.filter (·.1 = j)).map Prod.snd).prod = ntup j) := by rfl

/-- Length-indexed tuple presentation of a joint ordered factorisation of `ntup : Fin m → ℕ`. -/
def IsIndexedTupleJOF {m L : ℕ} (ntup : Fin m → ℕ) (jf : Fin L → Fin m × ℕ) : Prop :=
  IsTupleJOF ntup (List.ofFn jf)

lemma isIndexedTupleJOF_def {m L : ℕ} (ntup : Fin m → ℕ) (jf : Fin L → Fin m × ℕ) :
    IsIndexedTupleJOF ntup jf ↔ IsTupleJOF ntup (List.ofFn jf) := by rfl

lemma IsTupleJOF.one_lt_tuple {m : ℕ} {ntup : Fin m → ℕ} {ps : List (Fin m × ℕ)}
    (h : IsTupleJOF ntup ps) (j : Fin m) : 1 < ntup j := h.1 j

lemma IsTupleJOF.one_le_length {m : ℕ} {ntup : Fin m → ℕ} {ps : List (Fin m × ℕ)}
    (h : IsTupleJOF ntup ps) : 1 ≤ ps.length := h.2.1

lemma IsTupleJOF.isChain_fst {m : ℕ} {ntup : Fin m → ℕ} {ps : List (Fin m × ℕ)}
    (h : IsTupleJOF ntup ps) : (ps.map Prod.fst).IsChain (· ≠ ·) := h.2.2.1

lemma IsTupleJOF.one_lt_snd {m : ℕ} {ntup : Fin m → ℕ} {ps : List (Fin m × ℕ)}
    (h : IsTupleJOF ntup ps) {p : Fin m × ℕ} (hp : p ∈ ps) : 1 < p.2 := h.2.2.2.1 p hp

lemma IsTupleJOF.filter_prod_eq {m : ℕ} {ntup : Fin m → ℕ} {ps : List (Fin m × ℕ)}
    (h : IsTupleJOF ntup ps) (j : Fin m) :
    ((ps.filter (·.1 = j)).map Prod.snd).prod = ntup j := h.2.2.2.2 j

lemma IsTupleJOF.one_le_parts {m : ℕ} {ntup : Fin m → ℕ} {ps : List (Fin m × ℕ)}
    (h : IsTupleJOF ntup ps) : 1 ≤ m := by
  have hlen := h.one_le_length
  rcases ps with _ | ⟨⟨j, _⟩, _⟩
  · simp at hlen
  · exact Nat.pos_of_ne_zero fun hm0 ↦ Fin.elim0 (hm0 ▸ j)

lemma IsTupleJOF.mem_map_fst {m : ℕ} {ntup : Fin m → ℕ} {ps : List (Fin m × ℕ)}
    (h : IsTupleJOF ntup ps) (j : Fin m) : j ∈ ps.map Prod.fst := by
  have hprod := h.filter_prod_eq j
  have hgt := h.one_lt_tuple j
  have hne : ps.filter (·.1 = j) ≠ [] := fun he ↦ by rw [he] at hprod; simp at hprod; omega
  obtain ⟨⟨j', f⟩, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hps, hj'⟩ := List.mem_filter.mp hmem
  rw [decide_eq_true_eq] at hj'
  subst hj'
  exact List.mem_map_of_mem hps

lemma IsTupleJOF.prod_snd_eq {m : ℕ} {ntup : Fin m → ℕ} {ps : List (Fin m × ℕ)}
    (h : IsTupleJOF ntup ps) : (ps.map Prod.snd).prod = ∏ j, ntup j := by
  rw [← prod_filter_fst_map_snd]
  exact Finset.prod_congr rfl fun j _ ↦ h.filter_prod_eq j

/-- Carrier type of joint ordered factorisations of a fixed tuple `ntup : Fin m → ℕ`. -/
@[ext]
structure TupleJOF {m : ℕ} (ntup : Fin m → ℕ) where
  /-- Underlying ordered list of `(index, factor)` pairs. -/
  toList : List (Fin m × ℕ)
  /-- Proof that `toList` is a joint ordered factorisation of `ntup`. -/
  isTupleJOF : IsTupleJOF ntup toList

/-- An $m$-part joint ordered factorisation arising from $n$ ($n > 1$) is a joint ordered
factorisation of some $m$-tuple $(n_1, \dots, n_m)$ with $n_j > 1$ and $\prod_{j=1}^m n_j = n$. -/
def IsMPartJOF (m n : ℕ) (ps : List (Fin m × ℕ)) : Prop :=
  1 < n ∧ ∃ ntup : Fin m → ℕ, (∏ j, ntup j = n) ∧ IsTupleJOF ntup ps

lemma isMPartJOF_def (m n : ℕ) (ps : List (Fin m × ℕ)) :
    IsMPartJOF m n ps ↔ 1 < n ∧ ∃ ntup : Fin m → ℕ, (∏ j, ntup j = n) ∧ IsTupleJOF ntup ps := by
  rfl

lemma IsMPartJOF.one_lt {m n : ℕ} {ps : List (Fin m × ℕ)} (h : IsMPartJOF m n ps) : 1 < n := h.1

/-- Intrinsic characterization of $m$-part joint ordered factorisations arising from $n$:
$n > 1$, $m \ge 1$, adjacent indices in `ps` are distinct, every index in `Fin m` occurs at least
once, every factor exceeds $1$, and the product of all factors equals $n$. -/
theorem isMPartJOF_iff {m n : ℕ} {ps : List (Fin m × ℕ)} :
    IsMPartJOF m n ps ↔
      1 < n ∧ 1 ≤ m ∧
        (ps.map Prod.fst).IsChain (· ≠ ·) ∧
        (∀ j : Fin m, j ∈ ps.map Prod.fst) ∧
        (∀ p ∈ ps, 1 < p.2) ∧
        (ps.map Prod.snd).prod = n := by
  constructor
  · rintro ⟨hn, ntup, hprod, htup⟩
    exact ⟨hn, htup.one_le_parts, htup.isChain_fst, htup.mem_map_fst,
      fun p hp ↦ htup.one_lt_snd hp, htup.prod_snd_eq.trans hprod⟩
  · rintro ⟨hn, hm, hchain, hsurj, hgt, hprod⟩
    let ntup : Fin m → ℕ := fun j ↦ ((ps.filter (·.1 = j)).map Prod.snd).prod
    have hntup_gt : ∀ j : Fin m, 1 < ntup j := fun j ↦ by
      obtain ⟨p, hp, hpj⟩ := List.mem_map.mp (hsurj j)
      have hmem_filt : p ∈ ps.filter (·.1 = j) :=
        List.mem_filter.mpr ⟨hp, decide_eq_true hpj⟩
      exact one_lt_list_prod_of_mem
        (fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact hgt q (List.mem_of_mem_filter hq))
        (List.ne_nil_of_mem (List.mem_map_of_mem hmem_filt))
    have hlen : 1 ≤ ps.length := by
      obtain ⟨p, hp, _⟩ := List.mem_map.mp (hsurj ⟨0, hm⟩)
      exact List.length_pos_of_mem hp
    refine ⟨hn, ntup, ?_, hntup_gt, hlen, hchain, hgt, fun _ ↦ rfl⟩
    exact (prod_filter_fst_map_snd ps).trans hprod

/-- The underlying $m$-tuple $(n_1, \dots, n_m)$ of an $m$-part joint ordered factorisation is
uniquely determined by its fiber products. -/
theorem existsUnique_tuple_of_isMPartJOF {m n : ℕ} {ps : List (Fin m × ℕ)}
    (h : IsMPartJOF m n ps) :
    ∃! ntup : Fin m → ℕ, (∏ j, ntup j = n) ∧ IsTupleJOF ntup ps := by
  obtain ⟨_, ntup, hprod, htup⟩ := h
  refine ⟨ntup, ⟨hprod, htup⟩, fun ntup' ⟨_, htup'⟩ ↦ funext fun j ↦ ?_⟩
  rw [← htup'.filter_prod_eq j, htup.filter_prod_eq j]

/-- Carrier type of $m$-part joint ordered factorisations arising from $n$. -/
@[ext]
structure MPartJOF (m n : ℕ) where
  /-- Underlying ordered list of `(index, factor)` pairs. -/
  toList : List (Fin m × ℕ)
  /-- Proof that `toList` is an $m$-part joint ordered factorisation arising from `n`. -/
  isMPartJOF : IsMPartJOF m n toList

/-- A joint ordered factorisation arising from $n$ is an $m$-part joint ordered factorisation
arising from $n$ for some number of parts $m \in \mathbb{N}$. -/
@[ext]
structure AllJOF (n : ℕ) where
  /-- Number of parts $m$. -/
  parts : ℕ
  /-- Underlying $m$-part joint ordered factorisation arising from $n$. -/
  jof : MPartJOF parts n

/-! ### Length bounds and path-coloring / ordered-factorisation stratification -/

lemma IsMPartJOF.parts_le_length {m n : ℕ} {ps : List (Fin m × ℕ)} (h : IsMPartJOF m n ps) :
    m ≤ ps.length := by
  rw [isMPartJOF_iff] at h
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ (ps.map Prod.fst).toFinset := fun j _ ↦
    List.mem_toFinset.mpr (h.2.2.2.1 j)
  calc m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
    _ ≤ (ps.map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ (ps.map Prod.fst).length := List.toFinset_card_le _
    _ = ps.length := List.length_map _

lemma IsMPartJOF.mem_fixedLengthFactorizations {m n : ℕ} {ps : List (Fin m × ℕ)}
    (h : IsMPartJOF m n ps) :
    (fun i : Fin ps.length ↦ (ps[i.1]'i.2).2) ∈ Nat.fixedLengthFactorizations ps.length n := by
  rw [isMPartJOF_iff] at h
  rw [Nat.mem_fixedLengthFactorizations]
  refine ⟨fun i ↦ h.2.2.2.2.1 _ (List.getElem_mem i.2), ?_⟩
  have hprod : List.prod (List.ofFn fun i : Fin ps.length ↦ (ps[i.1]'i.2).2) =
      (ps.map Prod.snd).prod := by
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [List.prod_ofFn] at hprod
  exact hprod.trans h.2.2.2.2.2

lemma IsMPartJOF.length_le_cardFactors {m n : ℕ} {ps : List (Fin m × ℕ)}
    (h : IsMPartJOF m n ps) : ps.length ≤ Ω n :=
  Nat.le_cardFactors_of_mem_fixedLengthFactorizations h.mem_fixedLengthFactorizations

lemma IsMPartJOF.parts_le_cardFactors {m n : ℕ} {ps : List (Fin m × ℕ)}
    (h : IsMPartJOF m n ps) : m ≤ Ω n :=
  h.parts_le_length.trans h.length_le_cardFactors

private lemma sigma_icc_pair_ext {m n : ℕ}
    {P : ℕ → Type} (L₁ L₂ : ℕ) (hL₁ : L₁ ∈ Finset.Icc m (Ω n)) (hL₂ : L₂ ∈ Finset.Icc m (Ω n))
    (x₁ : P L₁) (x₂ : P L₂) (hL : L₁ = L₂) (hx : hL ▸ x₁ = x₂) :
    (⟨⟨L₁, hL₁⟩, x₁⟩ : Σ L : Finset.Icc m (Ω n), P L.1) = ⟨⟨L₂, hL₂⟩, x₂⟩ := by
  subst hL; subst hx; rfl

/-- Length-stratified equivalence identifying `MPartJOF m n` (for `1 ≤ m` and `1 < n`) with triples
consisting of a length `L ∈ Finset.Icc m (Ω n)`, a surjective proper `m`-coloring of
`SimpleGraph.pathGraph L`, and a length-`L` ordered non-trivial factorisation of `n`. -/
def mPartJOFEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    MPartJOF m n ≃
      Σ L : Finset.Icc m (Ω n),
        {c : (SimpleGraph.pathGraph L.1).Coloring (Fin m) // Function.Surjective c} ×
          Nat.fixedLengthFactorizations L.1 n where
  toFun x :=
    let ps := x.toList
    let h := x.isMPartJOF
    let hIcc : ps.length ∈ Finset.Icc m (Ω n) :=
      Finset.mem_Icc.mpr ⟨h.parts_le_length, h.length_le_cardFactors⟩
    let c : (SimpleGraph.pathGraph ps.length).Coloring (Fin m) :=
      SimpleGraph.Coloring.mk (fun i ↦ (ps[i.1]'i.2).1) fun {u v} hadj ↦ by
        rw [SimpleGraph.pathGraph_adj] at hadj
        have hch := List.isChain_iff_getElem.mp (isMPartJOF_iff.mp h).2.2.1
        rcases hadj with huv | hvu
        · have hu : u.1 + 1 < (ps.map Prod.fst).length := by simp; omega
          simpa [← huv] using hch u.1 hu
        · have hv : v.1 + 1 < (ps.map Prod.fst).length := by simp; omega
          exact Ne.symm (by simpa [← hvu] using hch v.1 hv)
    have hsurj : Function.Surjective c := fun j ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((isMPartJOF_iff.mp h).2.2.2.1 j)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      exact ⟨⟨k, hk⟩, rfl⟩
    ⟨⟨ps.length, hIcc⟩, (⟨c, hsurj⟩, ⟨fun i ↦ (ps[i.1]'i.2).2, h.mem_fixedLengthFactorizations⟩)⟩
  invFun t :=
    let hf := Nat.mem_fixedLengthFactorizations.mp t.2.2.2
    let ps : List (Fin m × ℕ) := List.ofFn fun i : Fin t.1.1 ↦ (t.2.1.1 i, t.2.2.1 i)
    have hfst : ps.map Prod.fst = List.ofFn t.2.1.1 :=
      List.ext_getElem (by simp [ps]) fun i _ _ ↦ by simp [ps]
    have hsnd : ps.map Prod.snd = List.ofFn t.2.2.1 :=
      List.ext_getElem (by simp [ps]) fun i _ _ ↦ by simp [ps]
    ⟨ps, isMPartJOF_iff.mpr ⟨hn, hm, by
      rw [hfst, List.isChain_ofFn]
      exact fun i _ ↦ t.2.1.1.valid (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)),
      fun j ↦ by
        rw [hfst]
        obtain ⟨i, rfl⟩ := t.2.1.2 j
        exact List.mem_ofFn.mpr ⟨i, rfl⟩,
      fun p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact hf.1 i,
      by rw [hsnd, List.prod_ofFn, hf.2]⟩⟩
  left_inv x := by
    ext1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [SimpleGraph.Coloring.mk]
  right_inv t := by
    rcases t with ⟨⟨L, hL⟩, ⟨c, hsurj⟩, ⟨f, hf⟩⟩
    let ps : List (Fin m × ℕ) := List.ofFn fun i : Fin L ↦ (c i, f i)
    have hlen : ps.length = L := List.length_ofFn
    have haux : ∀ (L' : ℕ) (hL' : ps.length = L')
        (hIcc' : ps.length ∈ Finset.Icc m (Ω n))
        (c₀ : (SimpleGraph.pathGraph ps.length).Coloring (Fin m)) (hs₀ : Function.Surjective c₀)
        (f₀ : Nat.fixedLengthFactorizations ps.length n)
        (hc : ∀ i : Fin ps.length, c₀ i = (ps[i.1]'i.2).1)
        (hf₀ : ∀ i : Fin ps.length, f₀.1 i = (ps[i.1]'i.2).2)
        (c₁ : (SimpleGraph.pathGraph L').Coloring (Fin m)) (hs₁ : Function.Surjective c₁)
        (f₁ : Nat.fixedLengthFactorizations L' n)
        (hL₁ : L' ∈ Finset.Icc m (Ω n))
        (hc₁ : ∀ i : Fin ps.length, (ps[i.1]'i.2).1 = c₁ (i.cast hL'))
        (hf₁ : ∀ i : Fin ps.length, (ps[i.1]'i.2).2 = f₁.1 (i.cast hL')),
        (⟨⟨ps.length, hIcc'⟩, (⟨c₀, hs₀⟩, f₀)⟩ :
          Σ K : Finset.Icc m (Ω n),
            {c : (SimpleGraph.pathGraph K.1).Coloring (Fin m) // Function.Surjective c} ×
              Nat.fixedLengthFactorizations K.1 n) =
          ⟨⟨L', hL₁⟩, (⟨c₁, hs₁⟩, f₁)⟩ := by
      rintro L' rfl hIcc' c₀ hs₀ f₀ hc hf₀ c₁ hs₁ f₁ hL₁ hc₁ hf₁
      refine Sigma.ext (Subtype.ext rfl) ?_
      simp only [heq_eq_eq, Prod.mk.injEq, Subtype.mk.injEq]
      exact ⟨RelHom.ext fun i ↦ (hc i).trans (hc₁ i), Subtype.ext (funext fun i ↦
        (hf₀ i).trans (hf₁ i))⟩
    exact haux L hlen _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) c hsurj ⟨f, hf⟩ hL
      (fun i ↦ by simp [ps]; rfl) (fun i ↦ by simp [ps]; rfl)

@[simp]
lemma fst_coe_mPartJOFEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) (x : MPartJOF m n) :
    (mPartJOFEquiv hm hn x).1.1 = x.toList.length := by rfl

@[simp]
lemma toList_mPartJOFEquiv_symm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n)
    (t : Σ L : Finset.Icc m (Ω n),
      {c : (SimpleGraph.pathGraph L.1).Coloring (Fin m) // Function.Surjective c} ×
        Nat.fixedLengthFactorizations L.1 n) :
    ((mPartJOFEquiv hm hn).symm t).toList =
      List.ofFn fun i : Fin t.1.1 ↦ (t.2.1.1 i, t.2.2.1 i) := by rfl

/-- Finite type instance on `MPartJOF m n` for all `m, n : ℕ`. -/
noncomputable instance instFintypeMPartJOF (m n : ℕ) : Fintype (MPartJOF m n) := by
  by_cases hm : 1 ≤ m
  · by_cases hn : 1 < n
    · exact Fintype.ofEquiv _ (mPartJOFEquiv hm hn).symm
    · have : IsEmpty (MPartJOF m n) := ⟨fun x ↦ hn x.isMPartJOF.one_lt⟩
      exact Fintype.ofIsEmpty
  · have : IsEmpty (MPartJOF m n) := ⟨fun x ↦ hm (isMPartJOF_iff.mp x.isMPartJOF).2.1⟩
    exact Fintype.ofIsEmpty

/-- Equivalence of `AllJOF n` with the dependent sum over `1 ≤ m ≤ Ω(n)`. -/
def allJOFEquivSigmaIcc (n : ℕ) :
    AllJOF n ≃ Σ m : Finset.Icc 1 (Ω n), MPartJOF m.1 n where
  toFun x := ⟨⟨x.parts, Finset.mem_Icc.mpr
    ⟨(isMPartJOF_iff.mp x.jof.isMPartJOF).2.1, x.jof.isMPartJOF.parts_le_cardFactors⟩⟩, x.jof⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Finite type instance on `AllJOF n` for all `n : ℕ`. -/
noncomputable instance instFintypeAllJOF (n : ℕ) : Fintype (AllJOF n) :=
  Fintype.ofEquiv _ (allJOFEquivSigmaIcc n).symm

/-- Embedding of `TupleJOF ntup` (when `1 ≤ m` and `∀ j, 1 < ntup j`) as the fiber of
`MPartJOF m (∏ j, ntup j)` with prescribed part products `ntup`. -/
def tupleJOFEquivSubtype {m : ℕ} {ntup : Fin m → ℕ} (hm : 1 ≤ m) (hgt : ∀ j, 1 < ntup j) :
    TupleJOF ntup ≃
      {x : MPartJOF m (∏ j, ntup j) //
        ∀ j : Fin m, ((x.toList.filter (·.1 = j)).map Prod.snd).prod = ntup j} where
  toFun x :=
    have hn : 1 < ∏ j, ntup j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩)]
      have h0 : 1 < ntup ⟨0, hm⟩ := hgt ⟨0, hm⟩
      have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase ⟨0, hm⟩, ntup j :=
        Finset.one_le_prod fun j _ ↦ le_of_lt (hgt j)
      calc 1 < ntup ⟨0, hm⟩ * 1 := by omega
        _ ≤ ntup ⟨0, hm⟩ * ∏ j ∈ Finset.univ.erase ⟨0, hm⟩, ntup j :=
          Nat.mul_le_mul_left _ hrest
    ⟨⟨x.toList, hn, ntup, rfl, x.isTupleJOF⟩, x.isTupleJOF.filter_prod_eq⟩
  invFun y :=
    have hm' := isMPartJOF_iff.mp y.1.isMPartJOF
    ⟨y.1.toList, hgt, by
      obtain ⟨p, hp, _⟩ := List.mem_map.mp (hm'.2.2.2.1 ⟨0, hm⟩)
      exact List.length_pos_of_mem hp,
      hm'.2.2.1, hm'.2.2.2.2.1, y.2⟩
  left_inv x := by ext1; rfl
  right_inv y := by ext1; rfl

/-- Finite type instance on `TupleJOF ntup` for any `ntup : Fin m → ℕ`. -/
noncomputable instance instFintypeTupleJOF {m : ℕ} (ntup : Fin m → ℕ) :
    Fintype (TupleJOF ntup) := by
  classical
  by_cases hm : 1 ≤ m
  · by_cases hgt : ∀ j, 1 < ntup j
    · exact Fintype.ofEquiv _ (tupleJOFEquivSubtype hm hgt).symm
    · have : IsEmpty (TupleJOF ntup) := ⟨fun x ↦ hgt x.isTupleJOF.one_lt_tuple⟩
      exact Fintype.ofIsEmpty
  · have : IsEmpty (TupleJOF ntup) := ⟨fun x ↦ hm x.isTupleJOF.one_le_parts⟩
    exact Fintype.ofIsEmpty

/-- Exact count of $m$-part joint ordered factorisations arising from $n$ (`1 ≤ m`, `1 < n`):
$\mathcal{N}_m(n) = \sum_{L=m}^{\Omega(n)} m! \genfrac{\{}{\}}{0pt}{}{L - 1}{m - 1} c_L(n)$. -/
theorem card_mPartJOF {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    Fintype.card (MPartJOF m n) =
      ∑ L ∈ Finset.Icc m (Ω n),
        m.factorial * (L - 1).stirlingSecond (m - 1) *
          ArithmeticFunction.nontrivialDivisor L n := by
  rw [Fintype.card_congr (mPartJOFEquiv hm hn), Fintype.card_sigma,
    Finset.sum_coe_sort (Finset.Icc m (Ω n))
      (fun L : ℕ ↦ Fintype.card
        ({c : (SimpleGraph.pathGraph L).Coloring (Fin m) // Function.Surjective c} ×
          Nat.fixedLengthFactorizations L n))]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hL1 : 1 ≤ L := hm.trans (Finset.mem_Icc.mp hL).1
  rw [Fintype.card_prod, Fintype.card_coe,
    ← SimpleGraph.precisePathChromaticCount_def,
    SimpleGraph.precisePathChromaticCount_eq_factorial_mul_stirlingSecond hL1 hm,
    ← ArithmeticFunction.nontrivialDivisor_eq_card_fixedLengthFactorizations]

/-! ### Part-unlabeled $m$-part joint ordered factorisations (`Equiv.Perm (Fin m)`) -/

/-- Action of a part-index permutation `σ : Equiv.Perm (Fin m)` on an `(index, factor)` list. -/
def permMapJOF {m : ℕ} (σ : Equiv.Perm (Fin m)) (ps : List (Fin m × ℕ)) : List (Fin m × ℕ) :=
  ps.map (Prod.map σ id)

lemma permMapJOF_def {m : ℕ} (σ : Equiv.Perm (Fin m)) (ps : List (Fin m × ℕ)) :
    permMapJOF σ ps = ps.map (Prod.map σ id) := by rfl

@[simp]
lemma length_permMapJOF {m : ℕ} (σ : Equiv.Perm (Fin m)) (ps : List (Fin m × ℕ)) :
    (permMapJOF σ ps).length = ps.length := List.length_map _

@[simp]
lemma map_snd_permMapJOF {m : ℕ} (σ : Equiv.Perm (Fin m)) (ps : List (Fin m × ℕ)) :
    (permMapJOF σ ps).map Prod.snd = ps.map Prod.snd := by
  simp [permMapJOF, List.map_map, Function.comp_def]

@[simp]
lemma map_fst_permMapJOF {m : ℕ} (σ : Equiv.Perm (Fin m)) (ps : List (Fin m × ℕ)) :
    (permMapJOF σ ps).map Prod.fst = (ps.map Prod.fst).map σ := by
  simp [permMapJOF, List.map_map, Function.comp_def]

lemma IsMPartJOF.permMap {m n : ℕ} (σ : Equiv.Perm (Fin m)) {ps : List (Fin m × ℕ)}
    (h : IsMPartJOF m n ps) : IsMPartJOF m n (permMapJOF σ ps) := by
  rw [isMPartJOF_iff] at h ⊢
  refine ⟨h.1, h.2.1, ?_, fun j ↦ ?_, fun p hp ↦ ?_, by rw [map_snd_permMapJOF, h.2.2.2.2.2]⟩
  · rw [map_fst_permMapJOF]
    exact isChain_ne_map_inj σ.injective h.2.2.1
  · rw [map_fst_permMapJOF]
    exact List.mem_map.mpr ⟨σ.symm j, h.2.2.2.1 (σ.symm j), σ.apply_symm_apply j⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact h.2.2.2.2.1 q hq

/-- Left action of `Equiv.Perm (Fin m)` on `MPartJOF m n` by permuting part indices. -/
instance instMulActionPermMPartJOF (m n : ℕ) : MulAction (Equiv.Perm (Fin m)) (MPartJOF m n) where
  smul σ x := ⟨permMapJOF σ x.toList, x.isMPartJOF.permMap σ⟩
  one_smul x := by
    ext1
    change x.toList.map (Prod.map (1 : Equiv.Perm (Fin m)) id) = x.toList
    induction x.toList with
    | nil => rfl
    | cons p tl ih =>
      rcases p with ⟨j, f⟩
      exact congrArg ((j, f) :: ·) ih
  mul_smul σ τ x := by
    ext1
    change x.toList.map (Prod.map (σ * τ) id) =
      (x.toList.map (Prod.map τ id)).map (Prod.map σ id)
    induction x.toList with
    | nil => rfl
    | cons p tl ih =>
      rcases p with ⟨j, f⟩
      exact congrArg ((σ (τ j), f) :: ·) ih

@[simp]
lemma toList_perm_smul_mPartJOF {m n : ℕ} (σ : Equiv.Perm (Fin m)) (x : MPartJOF m n) :
    (σ • x).toList = permMapJOF σ x.toList := by rfl

/-- Freeness of the `Equiv.Perm (Fin m)` action on `MPartJOF m n`: since every part index in
`Fin m` occurs in `x.toList`, `σ • x = x` forces `σ = 1`. -/
theorem eq_one_of_perm_smul_mPartJOF_eq {m n : ℕ} {σ : Equiv.Perm (Fin m)} {x : MPartJOF m n}
    (h : σ • x = x) : σ = 1 := by
  have hlist : (x.toList.map Prod.fst).map σ = x.toList.map Prod.fst := by
    rw [← map_fst_permMapJOF, ← toList_perm_smul_mPartJOF, h]
  refine Equiv.ext fun j ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((isMPartJOF_iff.mp x.isMPartJOF).2.2.2.1 j)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hk_fst : k < (x.toList.map Prod.fst).length := by simpa using hk
  have hget := congrArg (fun l : List (Fin m) ↦ l[k]?) hlist
  rw [List.getElem?_map, List.getElem?_eq_getElem hk_fst] at hget
  simpa using hget

/-- Every element of `MPartJOF m n` has trivial stabilizer under `Equiv.Perm (Fin m)`. -/
theorem stabilizer_perm_mPartJOF_eq_bot (m n : ℕ) (x : MPartJOF m n) :
    MulAction.stabilizer (Equiv.Perm (Fin m)) x = ⊥ := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  exact ⟨eq_one_of_perm_smul_mPartJOF_eq, fun h ↦ by subst h; exact one_smul _ x⟩

/-- Part-unlabeled $m$-part joint ordered factorisations arising from $n$: equivalence classes of
`MPartJOF m n` modulo permutation of part indices in `Fin m`. -/
@[expose]
def UnlabeledMPartJOF (m n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin m)) (MPartJOF m n)

/-- Finite type instance on `UnlabeledMPartJOF m n`. -/
noncomputable instance instFintypeUnlabeledMPartJOF (m n : ℕ) :
    Fintype (UnlabeledMPartJOF m n) := by
  classical
  exact Quotient.fintype (MulAction.orbitRel (Equiv.Perm (Fin m)) (MPartJOF m n))

/-- Canonical $m!$-to-$1$ orbit equivalence
`MPartJOF m n ≃ UnlabeledMPartJOF m n × Perm (Fin m)`. -/
noncomputable def mPartJOFEquivUnlabeledProdPerm (m n : ℕ) :
    MPartJOF m n ≃ UnlabeledMPartJOF m n × Equiv.Perm (Fin m) :=
  MulAction.selfEquivOrbitsQuotientProd (stabilizer_perm_mPartJOF_eq_bot m n)

/-- Orbit-counting identity `m! * |UnlabeledMPartJOF m n| = |MPartJOF m n|`. -/
theorem factorial_mul_card_unlabeledMPartJOF (m n : ℕ) :
    m.factorial * Fintype.card (UnlabeledMPartJOF m n) = Fintype.card (MPartJOF m n) := by
  rw [Fintype.card_congr (mPartJOFEquivUnlabeledProdPerm m n), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, mul_comm]

/-- Exact count of part-unlabeled $m$-part joint ordered factorisations arising from $n$
(`1 ≤ m`, `1 < n`):
$\sum_{L=m}^{\Omega(n)} \genfrac{\{}{\}}{0pt}{}{L - 1}{m - 1} c_L(n)$. -/
theorem card_unlabeledMPartJOF {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    Fintype.card (UnlabeledMPartJOF m n) =
      ∑ L ∈ Finset.Icc m (Ω n),
        (L - 1).stirlingSecond (m - 1) * ArithmeticFunction.nontrivialDivisor L n := by
  have h := factorial_mul_card_unlabeledMPartJOF m n
  rw [card_mPartJOF hm hn] at h
  have hrhs :
      (∑ L ∈ Finset.Icc m (Ω n),
          m.factorial * (L - 1).stirlingSecond (m - 1) *
            ArithmeticFunction.nontrivialDivisor L n) =
        m.factorial * ∑ L ∈ Finset.Icc m (Ω n),
          (L - 1).stirlingSecond (m - 1) * ArithmeticFunction.nontrivialDivisor L n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hrhs] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) h

end Papers.arxiv_2609_38567
