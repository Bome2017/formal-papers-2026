module

public import Papers.arxiv_2604_13967.QuadricCharSum
public import Papers.arxiv_2604_13967.UniformityBound

/-!
# Rational Fiber Counting, Off-Diagonal $\xi$-Parameterization, and Pair-Count Reduction

This module formalizes the rational fiber parameterization $w(x) = (x^2 + x)/(x^q + x)^2$ of the
Niho difference function $g(x) = (x + 1)^{3q - 2} + x^{3q - 2}$, the exact Artin–Schreier fiber
cardinality formula over $P_0 = \{p \in F : p \ne 0 \land p \ne 1 \land p^q + p + 1 \ne 0\}$, the
off-diagonal pair bijection with `offDiagXiFinset F q`, the even-$m$ evaluation of the first
character sum $s_1$, and the master reduction of `sameDiffPairs F q` to character sums over
`offDiagXiFinset F q` in Section 2.3 (Lemma 4, and Lemma 5) of
Haode Yan and Kangquan Li, *A class of locally differentially $4$-uniform power functions with Niho
exponents* (`arXiv:2604.13967v1`).

## Main declarations

- `Papers.arxiv_2604_13967.stdAddChar₂_fqSubfield_eq_one`,
  `Papers.arxiv_2604_13967.card_filter_sq_add_self_and_pow_q_add_self_eq_one`:
  triviality of $\psi_F = \mathrm{stdAddChar}_2(F)$ on the subfield $\mathbb{F}_q \subseteq F$ and
  the joint Artin–Schreier / relative-trace fiber cardinality
  $|\{z \in F : z^2 + z = v \land z^q + z = 1\}| = 1 - \psi_q(v)$ for $v \in \mathbb{F}_q$.
- `Papers.arxiv_2604_13967.wMap`, `Papers.arxiv_2604_13967.hMap`,
  `Papers.arxiv_2604_13967.validPFinset`, `Papers.arxiv_2604_13967.vPVal`,
  `Papers.arxiv_2604_13967.vP`, `Papers.arxiv_2604_13967.nihoDiff_add_one_eq_hMap_wMap`,
  `Papers.arxiv_2604_13967.nihoDiff_ne_one_iff`:
  the rational map $w(x) = (x^2 + x)/(x^q + x)^2$, the auxiliary map $h(p) = (p^q + 1)/p^2$, the
  valid image domain $P_0$, the $\mathbb{F}_q$-valued invariant
  $v(p) = p^{q+1}/(p^q + p + 1)^2$, and the factorization $g(x) + 1 = h(w(x))$.
- `Papers.arxiv_2604_13967.card_filter_notMem_fqFinset_wMap_eq`,
  `Papers.arxiv_2604_13967.sum_validPFinset_one_sub_stdAddChar₂`,
  `Papers.arxiv_2604_13967.card_validPFinset`,
  `Papers.arxiv_2604_13967.sum_validPFinset_stdAddChar₂`:
  fiber cardinality $|\{x \in F \setminus \mathbb{F}_q : w(x) = p\}| = 1 - \psi_q(v(p))$,
  cardinality $|P_0| = q^2 - q - 2$, and total character sum over $P_0$.
- `Papers.arxiv_2604_13967.p1Xi`, `Papers.arxiv_2604_13967.p2Xi`,
  `Papers.arxiv_2604_13967.vP_p1Xi_eq_v1Xi`, `Papers.arxiv_2604_13967.vP_p2Xi_eq_v2Xi`,
  `Papers.arxiv_2604_13967.sum_offDiagXiFinset_v1Xi_of_even`:
  the rational parameterization $\xi \mapsto (p_1(\xi), p_2(\xi))$ of off-diagonal pairs
  $(p_1, p_2) \in P_0^2$ with $p_1 \ne p_2$ and $h(p_1) = h(p_2)$, identification of
  $v(p_i(\xi))$ with $v_i(\xi)$, and evaluation of $\sum_{\xi \in \Xi} \psi_q(v_1(\xi)) = -q - 2$
  for even $m$.
- `Papers.arxiv_2604_13967.sameDiffPairs_eq_offDiagXiFinset_charSum`:
  master reduction of `sameDiffPairs F q` to character sums over `offDiagXiFinset F q`.

## Source correspondence

- `locally4.tex`, Section 2.3 (lines 446–498): algebraic and
  character-sum reduction of the four-variable system solution counts $n_4$ and $N_4$ in Lemma 4
  and Lemma 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

open Finset

/-! ### Part 1: Character triviality on $\mathbb{F}_q$ and quadratic fiber cardinality -/

section SubfieldTraceAndFibers

variable {F : Type*} [Field F] [Fintype F] {q m : ℕ}

/-- The canonical characteristic-$2$ additive character `stdAddChar₂ F` of $F$ ($|F| = q^2$,
$q = 2^m$, $m \ge 1$) restricts trivially to the subfield
$\mathbb{F}_q = \mathrm{fqSubfield}\ F\ q\ m\ hq\ hm\ hcard$. -/
theorem stdAddChar₂_fqSubfield_eq_one [CharP F 2]
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    (v : fqSubfield F q m hq hm hcard) :
    stdAddChar₂ F (v : F) = 1 := by
  classical
  let E_q := fqSubfield F q m hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hfin : Module.finrank E_q F = 2 := by
    have hpow := Module.natCard_eq_pow_finrank (K := E_q) (V := F)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      card_fqSubfield hq hm hcard, hcard] at hpow
    exact Nat.pow_right_injective hq2 hpow.symm
  have hval : (v : F) = algebraMap E_q F v := rfl
  have htr : Algebra.trace E_q F (v : F) = 0 := by
    rw [hval, Algebra.trace_algebraMap, hfin, two_nsmul, CharTwo.add_self_eq_zero]
  have hcomp := congrArg (fun φ : AddChar F ℂ ↦ φ (v : F))
    (stdAddChar₂_comp_trace (F₀ := E_q) (E := F))
  dsimp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe] at hcomp
  rw [← hcomp, htr, stdAddChar₂_zero]

variable [DecidableEq F]

/-- For every $v \in \mathbb{F}_q \subseteq F$ ($|F| = q^2$, $q = 2^m$, $m \ge 1$), the joint fiber
$\{z \in F : z^2 + z = v \land z^q + z = 1\}$ has cardinality $1 - \psi_q(v)$ in $\mathbb{C}$. -/
theorem card_filter_sq_add_self_and_pow_q_add_self_eq_one
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    (v : fqSubfield F q m hq hm hcard) :
    ((Finset.univ.filter fun z : F ↦ z ^ 2 + z = (v : F) ∧ z ^ q + z = 1).card : ℂ) =
      1 - stdAddChar₂ (fqSubfield F q m hq hm hcard) v := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let E_q := fqSubfield F q m hq hm hcard
  let S : Finset F := Finset.univ.filter fun z : F ↦ z ^ 2 + z = (v : F)
  have hv_q : (v : F) ^ q = (v : F) := (mem_fqSubfield_iff hq hm hcard).mp v.2
  have hS_trace : ∀ z : F, z ^ 2 + z = (v : F) → (z ^ q = z ↔ z ^ q + z ≠ 1) := by
    intro z hz
    have htr_sq : (z ^ q + z) ^ 2 = z ^ q + z := by
      have hpow_q : (z ^ 2 + z) ^ q = (v : F) := by rw [hz, hv_q]
      rw [add_pow_q hq hm hcard, ← pow_mul, mul_comm 2 q, pow_mul] at hpow_q
      apply CharTwo.add_eq_zero.mp
      rw [add_sq_charTwo]
      calc (z ^ q) ^ 2 + z ^ 2 + (z ^ q + z)
          = ((z ^ q) ^ 2 + z ^ q) + (z ^ 2 + z) := by ring
        _ = (v : F) + (v : F) := by rw [hpow_q, hz]
        _ = 0 := CharTwo.add_self_eq_zero _
    have h01 : z ^ q + z = 0 ∨ z ^ q + z = 1 :=
      mem_gf2Finset_iff.mp (mem_gf2Finset_iff_sq_eq.mpr htr_sq)
    rw [← CharTwo.add_eq_zero (a := z ^ q) (b := z)]
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun z : F ↦ z ^ q = z)
  have hS_card : (S.card : ℂ) = 2 := by
    dsimp [S]
    rw [card_filter_sq_add_self_eq (E_q := F) (v : F),
      stdAddChar₂_fqSubfield_eq_one hq hm hcard v]
    norm_num
  have hsub_eq :
      (S.filter fun z : F ↦ z ^ q = z).card =
        (Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = v).card := by
    symm
    refine Finset.card_bij (fun y _ ↦ (y : F)) ?_ ?_ ?_
    · intro y hy
      have hy_eq : y ^ 2 + y = v := (Finset.mem_filter.mp hy).2
      have hy_q : (y : F) ^ q = (y : F) := (mem_fqSubfield_iff hq hm hcard).mp y.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hy_q⟩
      exact congrArg (Subtype.val : E_q → F) hy_eq
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hzq⟩
      have hz_eq : z ^ 2 + z = (v : F) := (Finset.mem_filter.mp hzS).2
      have hz_mem : z ∈ E_q := (mem_fqSubfield_iff hq hm hcard).mpr hzq
      exact ⟨⟨z, hz_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hz_eq⟩, rfl⟩
  have hnot_eq :
      S.filter (fun z : F ↦ ¬z ^ q = z) =
        Finset.univ.filter (fun z : F ↦ z ^ 2 + z = (v : F) ∧ z ^ q + z = 1) := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hz, hnot⟩ ↦ ⟨hz, not_not.mp ((hS_trace z hz).not.mp hnot)⟩,
      fun ⟨hz, h1⟩ ↦ ⟨hz, (hS_trace z hz).not.mpr (not_not.mpr h1)⟩⟩
  rw [hsub_eq, hnot_eq] at hsplit
  have hsplit_C :
      ((Finset.univ.filter fun y : E_q ↦ y ^ 2 + y = v).card : ℂ) +
        ((Finset.univ.filter fun z : F ↦ z ^ 2 + z = (v : F) ∧ z ^ q + z = 1).card : ℂ) =
        (S.card : ℂ) := by
    exact_mod_cast hsplit
  rw [card_filter_sq_add_self_eq (E_q := E_q) v, hS_card] at hsplit_C
  linear_combination hsplit_C

end SubfieldTraceAndFibers

/-! ### Part 2: The rational map $w(x) = (x^2 + x)/(x^q + x)^2$, its image $P_0$, and fibers -/

section RationalFiberMap

variable {F : Type*} [Field F] {q m : ℕ}

/-- The rational map $w(x) = (x^2 + x) / (x^q + x)^2$ factoring the Niho difference function
$g(x)$ on $F \setminus \mathbb{F}_q$. -/
def wMap (q : ℕ) (x : F) : F := (x ^ 2 + x) / (x ^ q + x) ^ 2

lemma wMap_def (q : ℕ) (x : F) : wMap q x = (x ^ 2 + x) / (x ^ q + x) ^ 2 := by rfl

/-- The auxiliary rational map $h(p) = (p^q + 1) / p^2$ satisfying $g(x) + 1 = h(w(x))$ for
$x \notin \mathbb{F}_q$. -/
def hMap (q : ℕ) (p : F) : F := (p ^ q + 1) / p ^ 2

lemma hMap_def (q : ℕ) (p : F) : hMap q p = (p ^ q + 1) / p ^ 2 := by rfl

/-- The $\mathbb{F}_q$-valued rational invariant $v(p) = p^{q+1} / (p^q + p + 1)^2$ controlling the
fiber cardinality of `wMap q` over $p$. -/
def vPVal (q : ℕ) (p : F) : F := p ^ (q + 1) / (p ^ q + p + 1) ^ 2

lemma vPVal_def (q : ℕ) (p : F) : vPVal q p = p ^ (q + 1) / (p ^ q + p + 1) ^ 2 := by rfl

variable [Fintype F]

/-- For every $p \in F$, `vPVal q p` belongs to the subfield
$\mathbb{F}_q = \mathrm{fqSubfield}\ F\ q\ m\ hq\ hm\ hcard$. -/
lemma vPVal_mem_fqSubfield (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    (p : F) : vPVal q p ∈ fqSubfield F q m hq hm hcard := by
  let E_q := fqSubfield F q m hq hm hcard
  rw [vPVal_def, ← xiNorm1_def, ← xiTrace_def]
  exact E_q.div_mem (xiNorm1_mem_fqSubfield hq hm hcard p)
    (E_q.pow_mem (E_q.add_mem (xiTrace_mem_fqSubfield hq hm hcard p) E_q.one_mem) 2)

/-- The fiber invariant $v(p) = p^{q+1} / (p^q + p + 1)^2$ as an element of
`fqSubfield F q m hq hm hcard`. -/
def vP (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (p : F) :
    fqSubfield F q m hq hm hcard :=
  ⟨vPVal q p, vPVal_mem_fqSubfield hq hm hcard p⟩

@[simp]
lemma coe_vP (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (p : F) :
    ((vP hq hm hcard p : fqSubfield F q m hq hm hcard) : F) = vPVal q p := by
  rfl

variable [DecidableEq F]

variable (F) in
/-- The finset $P_0 = \{p \in F : p \ne 0 \land p \ne 1 \land p^q + p + 1 \ne 0\}$ of valid image
values of `wMap q` on $\{x \in F : g(x) \ne 1\}$. -/
def validPFinset (q : ℕ) : Finset F :=
  Finset.univ.filter fun p : F ↦ p ≠ 0 ∧ p ≠ 1 ∧ p ^ q + p + 1 ≠ 0

variable (F) in
lemma validPFinset_def (q : ℕ) :
    validPFinset F q =
      Finset.univ.filter fun p : F ↦ p ≠ 0 ∧ p ≠ 1 ∧ p ^ q + p + 1 ≠ 0 := by
  rfl

@[simp]
lemma mem_validPFinset_iff {p : F} :
    p ∈ validPFinset F q ↔ p ≠ 0 ∧ p ≠ 1 ∧ p ^ q + p + 1 ≠ 0 := by
  simp [validPFinset]

private lemma notMem_gf2Finset_of_notMem_fqFinset (hcard : Fintype.card F = q ^ 2)
    {x : F} (hx : x ∉ fqFinset F q) : x ∉ gf2Finset F := by
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  intro hgf2
  apply hx
  rw [mem_fqFinset_iff]
  rcases mem_gf2Finset_iff.mp hgf2 with rfl | rfl
  · exact zero_pow (by omega)
  · exact one_pow q

private lemma sq_add_self_ne_zero_of_notMem_fqFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    x ^ 2 + x ≠ 0 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hgf2 := notMem_gf2Finset_of_notMem_fqFinset hcard hx
  rcases (mem_gf2Finset_iff.not.trans not_or).mp hgf2 with ⟨hx0, hx1⟩
  rw [show x ^ 2 + x = x * (x + 1) by ring]
  exact mul_ne_zero hx0 fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)

private lemma pow_q_add_self_ne_zero_of_notMem_fqFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    x ^ q + x ≠ 0 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [mem_fqFinset_iff] at hx
  exact fun h ↦ hx (CharTwo.add_eq_zero.mp h)

/-- For every $x \notin \mathbb{F}_q$, $w(x) \ne 0$. -/
theorem wMap_ne_zero (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {x : F} (hx : x ∉ fqFinset F q) : wMap q x ≠ 0 :=
  div_ne_zero (sq_add_self_ne_zero_of_notMem_fqFinset hq hm hcard hx)
    (pow_ne_zero 2 (pow_q_add_self_ne_zero_of_notMem_fqFinset hq hm hcard hx))

/-- For every $x \notin \mathbb{F}_q$, $w(x)^q + w(x) + 1 = (x^q + x)^{-1}$. -/
theorem wMap_pow_q_add_self_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    (wMap q x) ^ q + wMap q x + 1 = (x ^ q + x)⁻¹ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have htr_ne : x ^ q + x ≠ 0 := pow_q_add_self_ne_zero_of_notMem_fqFinset hq hm hcard hx
  have htr_q : (x ^ q + x) ^ q = x ^ q + x := by
    rw [← xiTrace_def]
    exact (mem_fqSubfield_iff hq hm hcard).mp (xiTrace_mem_fqSubfield hq hm hcard x)
  have hden_q : ((x ^ q + x) ^ 2) ^ q = (x ^ q + x) ^ 2 := by
    rw [← pow_mul, mul_comm 2 q, pow_mul, htr_q]
  have hnum_q : (x ^ 2 + x) ^ q = (x ^ q) ^ 2 + x ^ q := by
    rw [add_pow_q hq hm hcard, ← pow_mul, mul_comm 2 q, pow_mul]
  rw [wMap_def, div_pow, hden_q, hnum_q, ← add_div, div_add_one (pow_ne_zero 2 htr_ne)]
  have hnum : (x ^ q) ^ 2 + x ^ q + (x ^ 2 + x) + (x ^ q + x) ^ 2 = x ^ q + x := by
    rw [add_sq_charTwo]
    calc (x ^ q) ^ 2 + x ^ q + (x ^ 2 + x) + ((x ^ q) ^ 2 + x ^ 2)
        = (x ^ q + x) + ((x ^ q) ^ 2 + (x ^ q) ^ 2) + (x ^ 2 + x ^ 2) := by ring
      _ = x ^ q + x := by
          rw [CharTwo.add_self_eq_zero ((x ^ q) ^ 2), CharTwo.add_self_eq_zero (x ^ 2),
            add_zero, add_zero]
  rw [hnum, sq, div_mul_eq_div_div, div_self htr_ne, one_div]

/-- For every $x \notin \mathbb{F}_q$, $w(x)^q + w(x) + 1 \ne 0$. -/
theorem wMap_pow_q_add_self_add_one_ne_zero (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    (wMap q x) ^ q + wMap q x + 1 ≠ 0 := by
  rw [wMap_pow_q_add_self_add_one hq hm hcard hx]
  exact inv_ne_zero (pow_q_add_self_ne_zero_of_notMem_fqFinset hq hm hcard hx)

/-- For every $x \notin \mathbb{F}_q$, the Niho difference function factors through `wMap` and
`hMap` as $g(x) + 1 = h(w(x))$. -/
theorem nihoDiff_add_one_eq_hMap_wMap (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    nihoDiff q x + 1 = hMap q (wMap q x) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hgf2 := notMem_gf2Finset_of_notMem_fqFinset hcard hx
  have htr_ne : x ^ q + x ≠ 0 := pow_q_add_self_ne_zero_of_notMem_fqFinset hq hm hcard hx
  have hsq_ne : x ^ 2 + x ≠ 0 := sq_add_self_ne_zero_of_notMem_fqFinset hq hm hcard hx
  have hden2_ne : (x ^ q + x) ^ 2 ≠ 0 := pow_ne_zero 2 htr_ne
  have hwq1 : (wMap q x) ^ q + 1 = (x ^ q + x ^ 2) / (x ^ q + x) ^ 2 := by
    have hw := wMap_pow_q_add_self_add_one hq hm hcard hx
    have hw' : (wMap q x) ^ q + 1 = wMap q x + (x ^ q + x)⁻¹ := by
      apply CharTwo.add_eq_zero.mp
      calc ((wMap q x) ^ q + 1) + (wMap q x + (x ^ q + x)⁻¹)
          = ((wMap q x) ^ q + wMap q x + 1) + (x ^ q + x)⁻¹ := by ring
        _ = 0 := by rw [hw, CharTwo.add_self_eq_zero]
    rw [hw', wMap_def]
    have hinv : (x ^ q + x)⁻¹ = (x ^ q + x) / (x ^ q + x) ^ 2 := by
      rw [sq, div_mul_eq_div_div, div_self htr_ne, one_div]
    rw [hinv, ← add_div]
    congr 1
    calc (x ^ 2 + x) + (x ^ q + x) = (x ^ q + x ^ 2) + (x + x) := by ring
      _ = x ^ q + x ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [nihoDiff_add_one_of_notMem_gf2Finset hq hm hcard hgf2, hMap_def, hwq1, wMap_def, div_pow,
    div_eq_div_iff (pow_ne_zero 2 hsq_ne)
      (div_ne_zero (pow_ne_zero 2 hsq_ne) (pow_ne_zero 2 hden2_ne))]
  calc (x ^ q + x) ^ 2 * (x ^ q + x ^ 2) * ((x ^ 2 + x) ^ 2 / ((x ^ q + x) ^ 2) ^ 2)
      = ((x ^ q + x) ^ 2 * (x ^ q + x ^ 2) / ((x ^ q + x) ^ 2) ^ 2) * (x ^ 2 + x) ^ 2 := by ring
    _ = (x ^ q + x ^ 2) / (x ^ q + x) ^ 2 * (x ^ 2 + x) ^ 2 := by
        rw [sq ((x ^ q + x) ^ 2), mul_div_mul_left _ _ hden2_ne]

/-- For every $x \in F$, $g(x) \ne 1$ if and only if $x \notin \mathbb{F}_q$ and $w(x) \ne 1$. -/
theorem nihoDiff_ne_one_iff (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} :
    nihoDiff q x ≠ 1 ↔ x ∉ fqFinset F q ∧ wMap q x ≠ 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [Ne, nihoDiff_eq_one_iff hq hm hcard, not_or]
  refine and_congr_right fun hx ↦ not_congr ?_
  have hden_ne : (x ^ q + x) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_q_add_self_ne_zero_of_notMem_fqFinset hq hm hcard hx)
  rw [wMap_def, div_eq_one_iff_eq hden_ne, add_sq_charTwo]
  constructor
  · intro hxq2
    have hx4 : x ^ 4 = x := pow_four_eq_self_of_pow_q_eq_sq hcard hxq2
    have hxq_sq : (x ^ q) ^ 2 = x := by
      calc (x ^ q) ^ 2 = (x ^ 2) ^ 2 := by rw [hxq2]
        _ = x ^ 4 := by ring
        _ = x := hx4
    rw [hxq_sq, add_comm]
  · intro hsum
    have hxq_sq : (x ^ q) ^ 2 = x := by
      calc (x ^ q) ^ 2 = ((x ^ q) ^ 2 + x ^ 2) + x ^ 2 := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (x ^ 2 + x) + x ^ 2 := by rw [← hsum]
        _ = x + (x ^ 2 + x ^ 2) := by ring
        _ = x := by rw [CharTwo.add_self_eq_zero, add_zero]
    calc x ^ q = ((x ^ q) ^ 2) ^ q := by rw [hxq_sq]
      _ = (x ^ (q ^ 2)) ^ 2 := by ring
      _ = x ^ 2 := by rw [pow_card_eq_self hcard x]

/-- If $g(x) \ne 1$, then $w(x) \in P_0 = \mathrm{validPFinset}\ F\ q$. -/
theorem wMap_mem_validPFinset_of_nihoDiff_ne_one (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : nihoDiff q x ≠ 1) :
    wMap q x ∈ validPFinset F q := by
  rcases (nihoDiff_ne_one_iff hq hm hcard).mp hx with ⟨hnot_fq, hw1⟩
  exact mem_validPFinset_iff.mpr
    ⟨wMap_ne_zero hq hm hcard hnot_fq, hw1,
      wMap_pow_q_add_self_add_one_ne_zero hq hm hcard hnot_fq⟩

/-- For any $p \in F$ with $p \ne 0$ and $p^q + p + 1 \ne 0$, the fiber
$\{x \in F : x \notin \mathbb{F}_q \land w(x) = p\}$ has cardinality
$1 - \psi_q(v(p))$ in $\mathbb{C}$. -/
theorem card_filter_notMem_fqFinset_wMap_eq
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {p : F} (hp0 : p ≠ 0) (hpq : p ^ q + p + 1 ≠ 0) :
    ((Finset.univ.filter fun x : F ↦ x ∉ fqFinset F q ∧ wMap q x = p).card : ℂ) =
      1 - stdAddChar₂ (fqSubfield F q m hq hm hcard) (vP hq hm hcard p) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let E_q := fqSubfield F q m hq hm hcard
  let D : F := p ^ q + p + 1
  have hD_mem : D ∈ E_q := by
    change p ^ q + p + 1 ∈ E_q
    rw [← xiTrace_def]
    exact E_q.add_mem (xiTrace_mem_fqSubfield hq hm hcard p) E_q.one_mem
  have hDq : D ^ q = D := (mem_fqSubfield_iff hq hm hcard).mp hD_mem
  let c : F := p / D
  have hp_eq : c * D = p := div_mul_cancel₀ p hpq
  have hD_ne : D ≠ 0 := right_ne_zero_of_mul (hp_eq.symm ▸ hp0)
  have hcq_add_c : c ^ q + c = (p ^ q + p) / D := by
    dsimp [c]; rw [div_pow, hDq, ← add_div]
  have hcq_add_c_add_D : (p ^ q + p) / D + D⁻¹ = 1 := by
    rw [← one_div, ← add_div, div_eq_one_iff_eq hpq]
  have hkey : p / D ^ 2 + (c ^ 2 + c) = vPVal q p := by
    dsimp [c, vPVal, D]
    rw [div_pow,
      show p / (p ^ q + p + 1) = (p * (p ^ q + p + 1)) / (p ^ q + p + 1) ^ 2 by
        rw [sq, mul_div_mul_right _ _ hpq],
      ← add_div, ← add_div]
    congr 1
    calc p + (p ^ 2 + p * (p ^ q + p + 1))
        = p * p ^ q + (p + p) + (p ^ 2 + p ^ 2) := by ring
      _ = p ^ (q + 1) := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero,
            pow_add, pow_one, mul_comm]
  rw [← card_filter_sq_add_self_and_pow_q_add_self_eq_one hq hm hcard (vP hq hm hcard p)]
  congr 1
  refine Finset.card_bij (fun x _ ↦ x + c) ?_ ?_ ?_
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hnot_fq, hwx⟩
    have htr_inv : (x ^ q + x)⁻¹ = D := by
      rw [← wMap_pow_q_add_self_add_one hq hm hcard hnot_fq, hwx]
    have htr_x : x ^ q + x = D⁻¹ := inv_injective (by rw [inv_inv, htr_inv])
    have hsq_x : x ^ 2 + x = p / D ^ 2 := by
      have hden_ne : (x ^ q + x) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (pow_q_add_self_ne_zero_of_notMem_fqFinset hq hm hcard hnot_fq)
      have hmul : x ^ 2 + x = p * (x ^ q + x) ^ 2 := (div_eq_iff hden_ne).mp hwx
      rw [hmul, htr_x, inv_pow, div_eq_mul_inv]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [coe_vP, add_sq_charTwo,
        show x ^ 2 + c ^ 2 + (x + c) = (x ^ 2 + x) + (c ^ 2 + c) by ring, hsq_x, hkey]
    · rw [add_pow_q hq hm hcard,
        show x ^ q + c ^ q + (x + c) = (x ^ q + x) + (c ^ q + c) by ring,
        htr_x, hcq_add_c, add_comm, hcq_add_c_add_D]
  · intro x₁ _ x₂ _ h; exact (add_left_inj c).mp h
  · intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨hz_sq, hz_tr⟩
    rw [coe_vP] at hz_sq
    let x : F := z + c
    have hzx : x + c = z := by
      dsimp [x]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have htr_x : x ^ q + x = D⁻¹ := by
      dsimp [x]
      rw [add_pow_q hq hm hcard,
        show z ^ q + c ^ q + (z + c) = (z ^ q + z) + (c ^ q + c) by ring,
        hz_tr, hcq_add_c, ← hcq_add_c_add_D]
      calc (p ^ q + p) / D + D⁻¹ + (p ^ q + p) / D
          = D⁻¹ + ((p ^ q + p) / D + (p ^ q + p) / D) := by ring
        _ = D⁻¹ := by rw [CharTwo.add_self_eq_zero, add_zero]
    have hnot_fq : x ∉ fqFinset F q := by
      rw [mem_fqFinset_iff]
      intro hxq
      have h0 : x ^ q + x = 0 := by rw [hxq, CharTwo.add_self_eq_zero]
      exact inv_ne_zero hpq (htr_x.symm.trans h0)
    have hsq_x : x ^ 2 + x = p / D ^ 2 := by
      dsimp [x]
      rw [add_sq_charTwo,
        show z ^ 2 + c ^ 2 + (z + c) = (z ^ 2 + z) + (c ^ 2 + c) by ring,
        hz_sq, ← hkey]
      calc p / D ^ 2 + (c ^ 2 + c) + (c ^ 2 + c)
          = p / D ^ 2 + ((c ^ 2 + c) + (c ^ 2 + c)) := by ring
        _ = p / D ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]
    have hwx : wMap q x = p := by
      rw [wMap_def, hsq_x, htr_x, inv_pow, div_inv_eq_mul,
        div_mul_cancel₀ _ (pow_ne_zero 2 hD_ne)]
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_fq, hwx⟩, hzx⟩

/-- Summing $1 - \psi_q(v(p))$ over $p \in P_0 = \mathrm{validPFinset}\ F\ q$ counts all
$x \in F$ with $g(x) \ne 1$, yielding $q^2 - \delta_F(1, 1)$ in $\mathbb{C}$. -/
theorem sum_validPFinset_one_sub_stdAddChar₂
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    ∑ p ∈ validPFinset F q,
      (1 - stdAddChar₂ (fqSubfield F q m hq hm hcard) (vP hq hm hcard p)) =
      (q : ℂ) ^ 2 - (Function.diffTableCount (nihoPowerFun F q) 1 1 : ℂ) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let U : Finset F := Finset.univ.filter fun x : F ↦ nihoDiff q x ≠ 1
  have hmaps : ∀ x ∈ U, wMap q x ∈ validPFinset F q :=
    fun x hx ↦ wMap_mem_validPFinset_of_nihoDiff_ne_one hq hm hcard (Finset.mem_filter.mp hx).2
  have hfib_card : (U.card : ℂ) =
      ∑ p ∈ validPFinset F q,
        (1 - stdAddChar₂ (fqSubfield F q m hq hm hcard) (vP hq hm hcard p)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases mem_validPFinset_iff.mp hp with ⟨hp0, hp1, hpq⟩
    have hfilter_eq :
        U.filter (fun x : F ↦ wMap q x = p) =
          Finset.univ.filter (fun x : F ↦ x ∉ fqFinset F q ∧ wMap q x = p) := by
      ext x
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and,
        nihoDiff_ne_one_iff hq hm hcard]
      exact ⟨fun ⟨⟨hnot_fq, _⟩, hwx⟩ ↦ ⟨hnot_fq, hwx⟩,
        fun ⟨hnot_fq, hwx⟩ ↦ ⟨⟨hnot_fq, hwx ▸ hp1⟩, hwx⟩⟩
    rw [hfilter_eq, card_filter_notMem_fqFinset_wMap_eq hq hm hcard hp0 hpq]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset F)) (fun x : F ↦ nihoDiff q x = 1)
  rw [Finset.card_univ, hcard, ← diffTableCount_nihoPowerFun_one_eq_card 1] at hsplit
  have hsplit_C :
      (Function.diffTableCount (nihoPowerFun F q) 1 1 : ℂ) + (U.card : ℂ) = (q : ℂ) ^ 2 := by
    exact_mod_cast hsplit
  rw [← hfib_card]
  linear_combination hsplit_C

/-- The valid parameter finset $P_0 = \mathrm{validPFinset}\ F\ q$ has cardinality
$q^2 - q - 2$. -/
theorem card_validPFinset
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    (validPFinset F q).card = q ^ 2 - q - 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  let E_q := fqSubfield F q m hq hm hcard
  let T₁ : Finset F := Finset.univ.filter fun p : F ↦ p ^ q + p = 1
  have hmaps : ∀ z ∈ T₁, z ^ 2 + z ∈ Finset.univ.image (Subtype.val : E_q → F) := by
    intro z hz
    have hz1 : z ^ q + z = 1 := (Finset.mem_filter.mp hz).2
    have hmem : z ^ 2 + z ∈ E_q := by
      rw [mem_fqSubfield_iff, add_pow_q hq hm hcard, ← pow_mul, mul_comm 2 q, pow_mul]
      apply CharTwo.add_eq_zero.mp
      calc ((z ^ q) ^ 2 + z ^ q) + (z ^ 2 + z)
          = (z ^ q + z) ^ 2 + (z ^ q + z) := by rw [add_sq_charTwo]; ring
        _ = 1 ^ 2 + 1 := by rw [hz1]
        _ = 0 := by rw [one_pow, CharTwo.add_self_eq_zero]
    exact Finset.mem_image.mpr ⟨⟨z ^ 2 + z, hmem⟩, Finset.mem_univ _, rfl⟩
  have hT₁_C : (T₁.card : ℂ) = (q : ℂ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum,
      Finset.sum_image (fun v₁ _ v₂ _ h ↦ Subtype.ext h)]
    have hfib : ∀ v ∈ (Finset.univ : Finset E_q),
        ((T₁.filter fun z : F ↦ z ^ 2 + z = (v : F)).card : ℂ) =
          1 - stdAddChar₂ E_q v := by
      intro v _
      rw [← card_filter_sq_add_self_and_pow_q_add_self_eq_one hq hm hcard v]
      congr 2; ext z
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [Finset.sum_congr rfl hfib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_fqSubfield hq hm hcard, nsmul_eq_mul, mul_one, sum_stdAddChar₂, sub_zero]
  have hT₁_card : T₁.card = q := by exact_mod_cast hT₁_C
  let T_ne : Finset F := Finset.univ.filter fun p : F ↦ p ^ q + p + 1 ≠ 0
  have hT_split : T₁.card + T_ne.card = q ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F)) (fun p : F ↦ p ^ q + p + 1 = 0)
    have hT₁_eq : (Finset.univ.filter fun p : F ↦ p ^ q + p + 1 = 0) = T₁ := by
      ext p; simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, CharTwo.add_eq_zero]
    rw [hT₁_eq, Finset.card_univ, hcard] at h
    exact h
  have h0_mem : (0 : F) ∈ T_ne := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [zero_pow (by omega), add_zero, zero_add]
    exact one_ne_zero
  have h1_mem : (1 : F) ∈ T_ne.erase 0 := by
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨one_ne_zero, Finset.mem_univ _, ?_⟩
    rw [one_pow, CharTwo.add_self_eq_zero, zero_add]
    exact one_ne_zero
  have hvalid_eq : validPFinset F q = (T_ne.erase 0).erase 1 := by
    ext p
    simp only [validPFinset, T_ne, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and]
    tauto
  rw [hvalid_eq, Finset.card_erase_of_mem h1_mem, Finset.card_erase_of_mem h0_mem]
  omega

/-- Summing $\psi_q(v(p))$ over $p \in P_0 = \mathrm{validPFinset}\ F\ q$ yields
$\delta_F(1, 1) - q - 2$ in $\mathbb{C}$. -/
theorem sum_validPFinset_stdAddChar₂
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    ∑ p ∈ validPFinset F q,
      stdAddChar₂ (fqSubfield F q m hq hm hcard) (vP hq hm hcard p) =
      (Function.diffTableCount (nihoPowerFun F q) 1 1 : ℂ) - (q : ℂ) - 2 := by
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hq_sq : q + 2 ≤ q ^ 2 := by nlinarith
  have hle1 : q ≤ q ^ 2 := by omega
  have hle2 : 2 ≤ q ^ 2 - q := by omega
  have hcard_C : ((validPFinset F q).card : ℂ) = (q : ℂ) ^ 2 - (q : ℂ) - 2 := by
    rw [card_validPFinset hq hm hcard, Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_pow,
      Nat.cast_ofNat]
  have hsum := sum_validPFinset_one_sub_stdAddChar₂ hq hm hcard
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_C] at hsum
  linear_combination -hsum

end RationalFiberMap

/-! ### Part 3: Off-diagonal pair bijection with `offDiagXiFinset F q` and even-$m$ sum $s_1$ -/

section OffDiagPairBijection

variable {F : Type*} [Field F] {q m : ℕ}

/-- First component $p_1(\xi) = \xi / (\xi + \xi^{2q})$ of the rational parameterization of
off-diagonal pairs in $P_0 \times P_0$. -/
def p1Xi (q : ℕ) (ξ : F) : F := ξ / (ξ + ξ ^ (2 * q))

lemma p1Xi_def (q : ℕ) (ξ : F) : p1Xi q ξ = ξ / (ξ + ξ ^ (2 * q)) := by rfl

/-- Second component $p_2(\xi) = (\xi + 1) / (\xi + \xi^{2q})$ of the rational parameterization of
off-diagonal pairs in $P_0 \times P_0$. -/
def p2Xi (q : ℕ) (ξ : F) : F := (ξ + 1) / (ξ + ξ ^ (2 * q))

lemma p2Xi_def (q : ℕ) (ξ : F) : p2Xi q ξ = (ξ + 1) / (ξ + ξ ^ (2 * q)) := by rfl

variable [Fintype F]

private lemma add_one_add_pow_two_mul_q (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    (ξ + 1) + (ξ + 1) ^ (2 * q) = ξ + ξ ^ (2 * q) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [mul_comm 2 q, pow_mul, add_pow_q hq hm hcard, one_pow, add_sq_charTwo, one_pow,
    ← pow_mul, mul_comm q 2]
  calc ξ + 1 + (ξ ^ (2 * q) + 1) = ξ + ξ ^ (2 * q) + (1 + 1) := by ring
    _ = ξ + ξ ^ (2 * q) := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- In characteristic $2$, $p_2(\xi) = p_1(\xi + 1)$. -/
lemma p2Xi_eq_p1Xi_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    p2Xi q ξ = p1Xi q (ξ + 1) := by
  rw [p2Xi_def, p1Xi_def, add_one_add_pow_two_mul_q hq hm hcard]

private lemma add_pow_two_mul_q_pow_q (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    (ξ + ξ ^ (2 * q)) ^ q = ξ ^ q + ξ ^ 2 := by
  rw [add_pow_q hq hm hcard, ← pow_mul,
    show 2 * q * q = q ^ 2 * 2 by ring, pow_mul, pow_card_eq_self hcard]

private lemma p1Xi_pow_q_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hden : ξ + ξ ^ (2 * q) ≠ 0) :
    (p1Xi q ξ) ^ q + 1 = ξ ^ 2 / (ξ + ξ ^ (2 * q)) ^ q := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hden_q : (ξ + ξ ^ (2 * q)) ^ q ≠ 0 := pow_ne_zero q hden
  rw [p1Xi_def, div_pow, div_add_one hden_q]
  congr 1
  rw [add_pow_two_mul_q_pow_q hq hm hcard]
  calc ξ ^ q + (ξ ^ q + ξ ^ 2) = (ξ ^ q + ξ ^ q) + ξ ^ 2 := by ring
    _ = ξ ^ 2 := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- For every $\xi \in F$ with $\xi \ne 0$ and $\xi + \xi^{2q} \ne 0$,
$h(p_1(\xi)) = (\xi + \xi^{2q})^2 / (\xi + \xi^{2q})^q$. -/
lemma hMap_p1Xi (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ0 : ξ ≠ 0) (hden : ξ + ξ ^ (2 * q) ≠ 0) :
    hMap q (p1Xi q ξ) = (ξ + ξ ^ (2 * q)) ^ 2 / (ξ + ξ ^ (2 * q)) ^ q := by
  rw [hMap_def, p1Xi_pow_q_add_one hq hm hcard hden, p1Xi_def, div_pow,
    div_div_div_comm, div_self (pow_ne_zero 2 hξ0), one_div_div]

/-- For every $\xi \in F$ with $\xi \ne 0$, $\xi \ne 1$, and $\xi + \xi^{2q} \ne 0$,
$h(p_1(\xi)) = h(p_2(\xi))$. -/
theorem hMap_p1Xi_eq_hMap_p2Xi (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1)
    (hden : ξ + ξ ^ (2 * q) ≠ 0) :
    hMap q (p1Xi q ξ) = hMap q (p2Xi q ξ) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hξ1' : ξ + 1 ≠ 0 := fun h ↦ hξ1 (CharTwo.add_eq_zero.mp h)
  have hden' : (ξ + 1) + (ξ + 1) ^ (2 * q) ≠ 0 := by
    rwa [add_one_add_pow_two_mul_q hq hm hcard]
  rw [p2Xi_eq_p1Xi_add_one hq hm hcard, hMap_p1Xi hq hm hcard hξ0 hden,
    hMap_p1Xi hq hm hcard hξ1' hden', add_one_add_pow_two_mul_q hq hm hcard]

/-- For every $\xi \in F$ with $\xi + \xi^{2q} \ne 0$,
$p_1(\xi)^q + p_1(\xi) + 1 = \xi^{q+1}(\xi^{q+1} + 1) / (\xi + \xi^{2q})^{q+1}$. -/
lemma p1Xi_pow_q_add_self_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hden : ξ + ξ ^ (2 * q) ≠ 0) :
    (p1Xi q ξ) ^ q + p1Xi q ξ + 1 =
      ξ ^ (q + 1) * (ξ ^ (q + 1) + 1) / (ξ + ξ ^ (2 * q)) ^ (q + 1) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let A := ξ + ξ ^ (2 * q)
  have hAq : A ^ q ≠ 0 := pow_ne_zero q hden
  have h1 : (p1Xi q ξ) ^ q + p1Xi q ξ + 1 = ((p1Xi q ξ) ^ q + 1) + p1Xi q ξ := by ring
  rw [h1, p1Xi_pow_q_add_one hq hm hcard hden, p1Xi_def, div_add_div _ _ hAq hden,
    pow_succ A q]
  congr 1
  rw [add_pow_two_mul_q_pow_q hq hm hcard, pow_add ξ q 1, pow_one, mul_comm (ξ ^ q) ξ,
    mul_comm 2 q, pow_mul]
  calc ξ ^ 2 * (ξ + (ξ ^ q) ^ 2) + (ξ ^ q + ξ ^ 2) * ξ
      = (ξ * ξ ^ q) * (ξ * ξ ^ q + 1) + (ξ ^ 3 + ξ ^ 3) := by ring
    _ = (ξ * ξ ^ q) * (ξ * ξ ^ q + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- For every $\xi \in F$ with $\xi \ne 0$ and $\xi + \xi^{2q} \ne 0$,
$v(p_1(\xi)) = v_1(\xi)$ in $F$. -/
theorem vPVal_p1Xi_eq_v1XiVal (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ0 : ξ ≠ 0) (hden : ξ + ξ ^ (2 * q) ≠ 0) :
    vPVal q (p1Xi q ξ) = v1XiVal q ξ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let A := ξ + ξ ^ (2 * q)
  have hAq1_ne : A ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hden
  have hN1_ne : ξ ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hξ0
  have hstep1 :
      vPVal q (p1Xi q ξ) = A ^ (q + 1) / (ξ ^ (q + 1) * (ξ ^ (q + 1) + 1) ^ 2) := by
    rw [vPVal_def, p1Xi_pow_q_add_self_add_one hq hm hcard hden, p1Xi_def, div_pow, div_pow]
    change (ξ ^ (q + 1) / A ^ (q + 1)) /
        ((ξ ^ (q + 1) * (ξ ^ (q + 1) + 1)) ^ 2 / (A ^ (q + 1)) ^ 2) =
      A ^ (q + 1) / (ξ ^ (q + 1) * (ξ ^ (q + 1) + 1) ^ 2)
    rw [div_div_div_comm, sq (A ^ (q + 1)), div_mul_cancel_left₀ hAq1_ne,
      mul_pow, sq (ξ ^ (q + 1)), mul_assoc, div_mul_cancel_left₀ hN1_ne, inv_div_inv]
  rw [hstep1, v1XiVal_def, xiNorm1_def, xiNorm2_def, xiTrace_def]
  congr 1
  dsimp [A]
  rw [pow_succ _ q, add_pow_two_mul_q_pow_q hq hm hcard, mul_comm 2 q, pow_mul,
    pow_succ ξ q, pow_succ (ξ + 1) q, add_pow_q hq hm hcard, one_pow]
  let x := ξ; let y := ξ ^ q
  change (y + x ^ 2) * (x + y ^ 2) = (y * x) * ((y + 1) * (x + 1)) + (y + x) ^ 3
  calc (y + x ^ 2) * (x + y ^ 2)
      = (y * x) * ((y + 1) * (x + 1)) + (y + x) ^ 3 -
          (((x ^ 2 * y + x ^ 2 * y) + (x ^ 2 * y + x ^ 2 * y)) +
            ((x * y ^ 2 + x * y ^ 2) + (x * y ^ 2 + x * y ^ 2))) := by ring
    _ = (y * x) * ((y + 1) * (x + 1)) + (y + x) ^ 3 := by
        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, sub_zero]

/-- For every $\xi \in F$, $v_1(\xi + 1) = v_2(\xi)$ in $F$. -/
lemma v1XiVal_add_one_eq_v2XiVal (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    v1XiVal q (ξ + 1) = v2XiVal q ξ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hT : xiTrace q (ξ + 1) = xiTrace q ξ := by
    rw [xiTrace_def, xiTrace_def, add_pow_q hq hm hcard, one_pow]
    calc ξ ^ q + 1 + (ξ + 1) = ξ ^ q + ξ + (1 + 1) := by ring
      _ = ξ ^ q + ξ := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hN1 : xiNorm1 q (ξ + 1) = xiNorm2 q ξ := by
    rw [xiNorm1_def, xiNorm2_def]
  have hN2 : xiNorm2 q (ξ + 1) = xiNorm1 q ξ := by
    rw [xiNorm2_def, xiNorm1_def, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [v1XiVal_def, v2XiVal_def, hT, hN1, hN2, mul_comm (xiNorm2 q ξ) (xiNorm1 q ξ)]

/-- For every $\xi \in F$ with $\xi \ne 1$ and $\xi + \xi^{2q} \ne 0$,
$v(p_2(\xi)) = v_2(\xi)$ in $F$. -/
theorem vPVal_p2Xi_eq_v2XiVal (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ1 : ξ ≠ 1) (hden : ξ + ξ ^ (2 * q) ≠ 0) :
    vPVal q (p2Xi q ξ) = v2XiVal q ξ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hξ1' : ξ + 1 ≠ 0 := fun h ↦ hξ1 (CharTwo.add_eq_zero.mp h)
  have hden' : (ξ + 1) + (ξ + 1) ^ (2 * q) ≠ 0 := by
    rwa [add_one_add_pow_two_mul_q hq hm hcard]
  rw [p2Xi_eq_p1Xi_add_one hq hm hcard, vPVal_p1Xi_eq_v1XiVal hq hm hcard hξ1' hden',
    v1XiVal_add_one_eq_v2XiVal hq hm hcard]

/-- Subfield equality $v(p_1(\xi)) = v_1(\xi)$ in `fqSubfield F q m hq hm hcard`. -/
theorem vP_p1Xi_eq_v1Xi (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ0 : ξ ≠ 0) (hden : ξ + ξ ^ (2 * q) ≠ 0) :
    vP hq hm hcard (p1Xi q ξ) = v1Xi hq hm hcard ξ := by
  apply Subtype.ext
  rw [v1Xi_coe]
  exact vPVal_p1Xi_eq_v1XiVal hq hm hcard hξ0 hden

/-- Subfield equality $v(p_2(\xi)) = v_2(\xi)$ in `fqSubfield F q m hq hm hcard`. -/
theorem vP_p2Xi_eq_v2Xi (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ1 : ξ ≠ 1) (hden : ξ + ξ ^ (2 * q) ≠ 0) :
    vP hq hm hcard (p2Xi q ξ) = v2Xi hq hm hcard ξ := by
  apply Subtype.ext
  rw [v2Xi_coe]
  exact vPVal_p2Xi_eq_v2XiVal hq hm hcard hξ1 hden

private lemma add_pow_two_mul_q_ne_zero_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) :
    ξ + ξ ^ (2 * q) ≠ 0 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  intro h0
  have hpow : (ξ + ξ ^ (2 * q)) ^ q = 0 := by
    rw [h0, zero_pow (by have := two_le_of_card_eq_sq hcard; omega)]
  rw [add_pow_two_mul_q_pow_q hq hm hcard, CharTwo.add_eq_zero,
    pow_q_eq_sq_iff_of_even hq hm heven hcard] at hpow
  rcases hpow with rfl | rfl
  · exact hξ0 rfl
  · exact hξ1 rfl

variable [DecidableEq F]

/-- If $\xi \ne 0$, $\xi \ne 1$, $\xi + \xi^{2q} \ne 0$, and $\xi^{q+1} \ne 1$, then
$p_1(\xi) \in P_0 = \mathrm{validPFinset}\ F\ q$. -/
theorem p1Xi_mem_validPFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ0 : ξ ≠ 0)
    (hden : ξ + ξ ^ (2 * q) ≠ 0) (hN1 : ξ ^ (q + 1) ≠ 1) :
    p1Xi q ξ ∈ validPFinset F q := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [mem_validPFinset_iff]
  refine ⟨div_ne_zero hξ0 hden, ?_, ?_⟩
  · intro hp1
    have heq : ξ = ξ + ξ ^ (2 * q) := (div_eq_one_iff_eq hden).mp hp1
    have hpow0 : ξ ^ (2 * q) = 0 := by
      calc ξ ^ (2 * q) = (ξ + ξ) + ξ ^ (2 * q) := by
            rw [CharTwo.add_self_eq_zero, zero_add]
        _ = ξ + (ξ + ξ ^ (2 * q)) := by ring
        _ = 0 := by rw [← heq, CharTwo.add_self_eq_zero]
    exact pow_ne_zero (2 * q) hξ0 hpow0
  · rw [p1Xi_pow_q_add_self_add_one hq hm hcard hden]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero (q + 1) hξ0)
      (fun h ↦ hN1 (CharTwo.add_eq_zero.mp h))) (pow_ne_zero (q + 1) hden)

/-- If $\xi \in \mathrm{offDiagXiFinset}\ F\ q$, then $p_1(\xi) \in P_0$, $p_2(\xi) \in P_0$,
$p_1(\xi) \ne p_2(\xi)$, and $h(p_1(\xi)) = h(p_2(\xi))$. -/
theorem p1Xi_p2Xi_mem_and_ne_of_mem_offDiagXiFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {ξ : F} (hξ : ξ ∈ offDiagXiFinset F q) :
    p1Xi q ξ ∈ validPFinset F q ∧
      p2Xi q ξ ∈ validPFinset F q ∧
      p1Xi q ξ ≠ p2Xi q ξ ∧
      hMap q (p1Xi q ξ) = hMap q (p2Xi q ξ) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rcases mem_offDiagXiFinset_iff.mp hξ with ⟨hξ0, hξ1, hden, hN1, hN2⟩
  have hξ1' : ξ + 1 ≠ 0 := fun h ↦ hξ1 (CharTwo.add_eq_zero.mp h)
  have hden' : (ξ + 1) + (ξ + 1) ^ (2 * q) ≠ 0 := by
    rwa [add_one_add_pow_two_mul_q hq hm hcard]
  have hp1 : p1Xi q ξ ∈ validPFinset F q := p1Xi_mem_validPFinset hq hm hcard hξ0 hden hN1
  have hp2 : p2Xi q ξ ∈ validPFinset F q := by
    rw [p2Xi_eq_p1Xi_add_one hq hm hcard]
    exact p1Xi_mem_validPFinset hq hm hcard hξ1' hden' hN2
  have hsum : p1Xi q ξ + p2Xi q ξ = (ξ + ξ ^ (2 * q))⁻¹ := by
    rw [p1Xi_def, p2Xi_def, ← add_div]
    have hnum : ξ + (ξ + 1) = 1 := by
      calc ξ + (ξ + 1) = (ξ + ξ) + 1 := by ring
        _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
    rw [hnum, one_div]
  have hne : p1Xi q ξ ≠ p2Xi q ξ := fun heq ↦ by
    rw [heq, CharTwo.add_self_eq_zero] at hsum
    exact inv_ne_zero hden hsum.symm
  exact ⟨hp1, hp2, hne, hMap_p1Xi_eq_hMap_p2Xi hq hm hcard hξ0 hξ1 hden⟩

/-- For any sum $f(p_1, p_2)$ over off-diagonal pairs $(p_1, p_2) \in P_0 \times P_0$ satisfying
$p_1 \ne p_2$ and $h(p_1) = h(p_2)$, reindexing via $\xi \mapsto (p_1(\xi), p_2(\xi))$ transforms
the sum into a sum over $\xi \in \mathrm{offDiagXiFinset}\ F\ q$. -/
theorem sum_offDiagValidP_eq_sum_offDiagXiFinset {M : Type*} [AddCommMonoid M]
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (f : F × F → M) :
    ∑ p ∈ (validPFinset F q ×ˢ validPFinset F q).filter
        (fun p : F × F ↦ p.1 ≠ p.2 ∧ hMap q p.1 = hMap q p.2), f p =
      ∑ ξ ∈ offDiagXiFinset F q, f (p1Xi q ξ, p2Xi q ξ) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  symm
  refine Finset.sum_bij (fun ξ _ ↦ (p1Xi q ξ, p2Xi q ξ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ξ hξ
    rcases p1Xi_p2Xi_mem_and_ne_of_mem_offDiagXiFinset hq hm hcard hξ with
      ⟨hp1, hp2, hne, hh⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hne, hh⟩
  · intro ξ₁ hξ₁ ξ₂ hξ₂ h
    have hden₁ : ξ₁ + ξ₁ ^ (2 * q) ≠ 0 := (mem_offDiagXiFinset_iff.mp hξ₁).2.2.1
    have hden₂ : ξ₂ + ξ₂ ^ (2 * q) ≠ 0 := (mem_offDiagXiFinset_iff.mp hξ₂).2.2.1
    have hp1_eq : p1Xi q ξ₁ = p1Xi q ξ₂ := congrArg Prod.fst h
    have hp2_eq : p2Xi q ξ₁ = p2Xi q ξ₂ := congrArg Prod.snd h
    have hsum : ∀ ξ : F, p1Xi q ξ + p2Xi q ξ = (ξ + ξ ^ (2 * q))⁻¹ := fun ξ ↦ by
      rw [p1Xi_def, p2Xi_def, ← add_div,
        show ξ + (ξ + 1) = (ξ + ξ) + 1 by ring, CharTwo.add_self_eq_zero, zero_add, one_div]
    have hinv : ∀ {ξ : F}, ξ + ξ ^ (2 * q) ≠ 0 → p1Xi q ξ / (p1Xi q ξ + p2Xi q ξ) = ξ :=
      fun {ξ} hden ↦ by rw [hsum ξ, p1Xi_def, div_inv_eq_mul, div_mul_cancel₀ _ hden]
    rw [← hinv hden₁, ← hinv hden₂, hp1_eq, hp2_eq]
  · rintro ⟨p₁, p₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hne, hh⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hp₁, hp₂⟩
    rcases mem_validPFinset_iff.mp hp₁ with ⟨hp₁0, hp₁1, hp₁q⟩
    rcases mem_validPFinset_iff.mp hp₂ with ⟨hp₂0, _, hp₂q⟩
    let d : F := p₁ + p₂
    have hd0 : d ≠ 0 := fun h ↦ hne (CharTwo.add_eq_zero.mp h)
    let ξ : F := p₁ / d
    have hp₁_eq : d * ξ = p₁ := mul_div_cancel₀ p₁ hd0
    have hξ1_eq : ξ + 1 = p₂ / d := by
      dsimp [ξ, d]
      rw [div_add_one hd0]
      congr 1
      calc p₁ + (p₁ + p₂) = (p₁ + p₁) + p₂ := by ring
        _ = p₂ := by rw [CharTwo.add_self_eq_zero, zero_add]
    have hp₂_eq : d * (ξ + 1) = p₂ := by rw [hξ1_eq, mul_div_cancel₀ p₂ hd0]
    have hξ0 : ξ ≠ 0 := div_ne_zero hp₁0 hd0
    have hξ1' : ξ + 1 ≠ 0 := hξ1_eq.symm ▸ div_ne_zero hp₂0 hd0
    have hξ1 : ξ ≠ 1 := fun h ↦ hξ1' (by rw [h, CharTwo.add_self_eq_zero])
    let h := hMap q p₁
    have hp₁_h : p₁ ^ q + 1 = h * p₁ ^ 2 := (div_eq_iff (pow_ne_zero 2 hp₁0)).mp rfl
    have hp₂_h : p₂ ^ q + 1 = h * p₂ ^ 2 := (div_eq_iff (pow_ne_zero 2 hp₂0)).mp hh.symm
    have hd_h : d ^ q = h * d ^ 2 := by
      dsimp [d]
      rw [add_pow_q hq hm hcard, add_sq_charTwo]
      calc p₁ ^ q + p₂ ^ q = (p₁ ^ q + 1) + (p₂ ^ q + 1) - (1 + 1) := by ring
        _ = h * (p₁ ^ 2 + p₂ ^ 2) := by
            rw [hp₁_h, hp₂_h, CharTwo.add_self_eq_zero, sub_zero, mul_add]
    have hdq_mul : d ^ q * (ξ ^ q + ξ ^ 2) = 1 := by
      have h1 : p₁ ^ q = d ^ q * ξ ^ q := by rw [← hp₁_eq, mul_pow]
      have h2 : h * p₁ ^ 2 = d ^ q * ξ ^ 2 := by
        rw [← hp₁_eq, mul_pow, ← mul_assoc, ← hd_h]
      apply CharTwo.add_eq_zero.mp
      calc d ^ q * (ξ ^ q + ξ ^ 2) + 1
          = (d ^ q * ξ ^ q + 1) + d ^ q * ξ ^ 2 := by ring
        _ = (p₁ ^ q + 1) + h * p₁ ^ 2 := by rw [← h1, ← h2]
        _ = 0 := by rw [hp₁_h, CharTwo.add_self_eq_zero]
    have hd_mul : d * (ξ + ξ ^ (2 * q)) = 1 := by
      have hpow : (d ^ q * (ξ ^ q + ξ ^ 2)) ^ q = 1 ^ q := congrArg (· ^ q) hdq_mul
      have hdq2 : (d ^ q) ^ q = d := by rw [← pow_mul, ← sq, pow_card_eq_self hcard]
      have hξq2 : (ξ ^ q + ξ ^ 2) ^ q = ξ + ξ ^ (2 * q) := by
        rw [add_pow_q hq hm hcard, ← pow_mul, ← sq, pow_card_eq_self hcard, ← pow_mul,
          mul_comm 2 q]
      rw [mul_pow, hdq2, hξq2, one_pow] at hpow
      exact hpow
    have hden : ξ + ξ ^ (2 * q) ≠ 0 := right_ne_zero_of_mul (hd_mul ▸ one_ne_zero)
    have hA_eq : ξ + ξ ^ (2 * q) = d⁻¹ := eq_inv_of_mul_eq_one_right hd_mul
    have hp1Xi_eq : p1Xi q ξ = p₁ := by
      rw [p1Xi_def, hA_eq, div_inv_eq_mul, mul_comm, hp₁_eq]
    have hp2Xi_eq : p2Xi q ξ = p₂ := by
      rw [p2Xi_def, hA_eq, div_inv_eq_mul, mul_comm, hp₂_eq]
    have hN1 : ξ ^ (q + 1) ≠ 1 := by
      intro h1
      apply hp₁q
      rw [← hp1Xi_eq, p1Xi_pow_q_add_self_add_one hq hm hcard hden, h1,
        CharTwo.add_self_eq_zero, mul_zero, zero_div]
    have hN2 : (ξ + 1) ^ (q + 1) ≠ 1 := by
      intro h1
      apply hp₂q
      have hden' : (ξ + 1) + (ξ + 1) ^ (2 * q) ≠ 0 := by
        rwa [add_one_add_pow_two_mul_q hq hm hcard]
      rw [← hp2Xi_eq, p2Xi_eq_p1Xi_add_one hq hm hcard,
        p1Xi_pow_q_add_self_add_one hq hm hcard hden', h1,
        CharTwo.add_self_eq_zero, mul_zero, zero_div]
    exact ⟨ξ, mem_offDiagXiFinset_iff.mpr ⟨hξ0, hξ1, hden, hN1, hN2⟩,
      Prod.ext hp1Xi_eq hp2Xi_eq⟩

/-- When $m \ge 1$ is even ($q = 2^m$, $|F| = q^2$), the character sum of $\psi_q(v_1(\xi))$ over
$\xi \in \mathrm{offDiagXiFinset}\ F\ q$ evaluates to $-q - 2$. -/
theorem sum_offDiagXiFinset_v1Xi_of_even
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m) (hcard : Fintype.card F = q ^ 2) :
    ∑ ξ ∈ offDiagXiFinset F q,
      stdAddChar₂ (fqSubfield F q m hq hm hcard) (v1Xi hq hm hcard ξ) =
      -(q : ℂ) - 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let E_q := fqSubfield F q m hq hm hcard
  let S₁ : Finset F :=
    Finset.univ.filter fun ξ : F ↦ ξ ≠ 0 ∧ ξ ≠ 1 ∧ ξ + ξ ^ (2 * q) ≠ 0 ∧ ξ ^ (q + 1) ≠ 1
  have hbij_S₁ :
      ∑ ξ ∈ S₁, stdAddChar₂ E_q (v1Xi hq hm hcard ξ) =
        ∑ p ∈ validPFinset F q, stdAddChar₂ E_q (vP hq hm hcard p) := by
    refine Finset.sum_bij (fun ξ _ ↦ p1Xi q ξ) ?_ ?_ ?_ ?_
    · intro ξ hξ
      rcases (Finset.mem_filter.mp hξ).2 with ⟨hξ0, _, hden, hN1⟩
      exact p1Xi_mem_validPFinset hq hm hcard hξ0 hden hN1
    · intro ξ₁ hξ₁ ξ₂ hξ₂ hp_eq
      rcases (Finset.mem_filter.mp hξ₁).2 with ⟨hξ₁0, _, hden₁, _⟩
      rcases (Finset.mem_filter.mp hξ₂).2 with ⟨hξ₂0, _, hden₂, _⟩
      let A₁ := ξ₁ + ξ₁ ^ (2 * q)
      let A₂ := ξ₂ + ξ₂ ^ (2 * q)
      have hh_eq : A₁ ^ 2 / A₁ ^ q = A₂ ^ 2 / A₂ ^ q := by
        rw [← hMap_p1Xi hq hm hcard hξ₁0 hden₁, ← hMap_p1Xi hq hm hcard hξ₂0 hden₂, hp_eq]
      have hu_pow : (A₁ / A₂) ^ q = (A₁ / A₂) ^ 2 := by
        rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero q hden₂) (pow_ne_zero 2 hden₂)]
        have hcross :=
          (div_eq_div_iff (pow_ne_zero q hden₁) (pow_ne_zero q hden₂)).mp hh_eq
        linear_combination -hcross
      have hu1 : A₁ / A₂ = 1 :=
        ((pow_q_eq_sq_iff_of_even hq hm heven hcard).mp hu_pow).resolve_left
          (div_ne_zero hden₁ hden₂)
      have hA_eq : A₁ = A₂ := (div_eq_one_iff_eq hden₂).mp hu1
      have hdiv_eq : ξ₁ / A₁ = ξ₂ / A₁ := by
        change p1Xi q ξ₁ = ξ₂ / A₁
        rw [hp_eq, p1Xi_def, hA_eq]
      exact (div_left_inj₀ hden₁).mp hdiv_eq
    · intro p hp
      rcases mem_validPFinset_iff.mp hp with ⟨hp0, hp1, hpq⟩
      have hbp_bij : Function.Bijective
          (fun a : Finset.univ.erase (0 : F) ↦
            (⟨a.1 ^ 2 / a.1 ^ q, Finset.mem_erase.mpr
              ⟨div_ne_zero (pow_ne_zero 2 (Finset.mem_erase.mp a.2).1)
                (pow_ne_zero q (Finset.mem_erase.mp a.2).1),
                Finset.mem_univ _⟩⟩ : Finset.univ.erase (0 : F))) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
        intro a₁ a₂ h
        have ha₁ : a₁.1 ≠ 0 := (Finset.mem_erase.mp a₁.2).1
        have ha₂ : a₂.1 ≠ 0 := (Finset.mem_erase.mp a₂.2).1
        have hh_eq : a₁.1 ^ 2 / a₁.1 ^ q = a₂.1 ^ 2 / a₂.1 ^ q :=
          congrArg Subtype.val h
        have hu_pow : (a₁.1 / a₂.1) ^ q = (a₁.1 / a₂.1) ^ 2 := by
          rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero q ha₂) (pow_ne_zero 2 ha₂)]
          have hcross :=
            (div_eq_div_iff (pow_ne_zero q ha₁) (pow_ne_zero q ha₂)).mp hh_eq
          linear_combination -hcross
        have hu1 : a₁.1 / a₂.1 = 1 :=
          ((pow_q_eq_sq_iff_of_even hq hm heven hcard).mp hu_pow).resolve_left
            (div_ne_zero ha₁ ha₂)
        exact Subtype.ext ((div_eq_one_iff_eq ha₂).mp hu1)
      have hh0 : hMap q p ≠ 0 := by
        rw [hMap_def]
        refine div_ne_zero (fun h ↦ hp1 ?_) (pow_ne_zero 2 hp0)
        have hp_q : p ^ q = 1 := CharTwo.add_eq_zero.mp h
        calc p = (p ^ q) ^ q := by rw [← pow_mul, ← sq, pow_card_eq_self hcard]
          _ = 1 := by rw [hp_q, one_pow]
      rcases hbp_bij.surjective ⟨hMap q p, Finset.mem_erase.mpr ⟨hh0, Finset.mem_univ _⟩⟩ with
        ⟨⟨A, hA_mem⟩, hA_eq⟩
      have hA0 : A ≠ 0 := (Finset.mem_erase.mp hA_mem).1
      have hA_val : A ^ 2 / A ^ q = (p ^ q + 1) / p ^ 2 := congrArg Subtype.val hA_eq
      let ξ : F := p * A
      have hξ0 : ξ ≠ 0 := mul_ne_zero hp0 hA0
      have hAq_eq : A ^ q = ξ ^ q + ξ ^ 2 := by
        have hcross := (div_eq_div_iff (pow_ne_zero q hA0) (pow_ne_zero 2 hp0)).mp hA_val
        apply CharTwo.add_eq_zero.mp
        dsimp [ξ]
        rw [mul_pow p A q]
        calc A ^ q + (p ^ q * A ^ q + (p * A) ^ 2)
            = A ^ 2 * p ^ 2 + (p ^ q + 1) * A ^ q := by ring
          _ = 0 := by rw [hcross, CharTwo.add_self_eq_zero]
      have hA_rec : ξ + ξ ^ (2 * q) = A := by
        have hpow : (A ^ q) ^ q = (ξ ^ q + ξ ^ 2) ^ q := congrArg (· ^ q) hAq_eq
        have hAq2 : (A ^ q) ^ q = A := by rw [← pow_mul, ← sq, pow_card_eq_self hcard]
        have hξq2 : (ξ ^ q + ξ ^ 2) ^ q = ξ + ξ ^ (2 * q) := by
          rw [add_pow_q hq hm hcard, ← pow_mul, ← sq, pow_card_eq_self hcard, ← pow_mul,
            mul_comm 2 q]
        rw [hAq2, hξq2] at hpow
        exact hpow.symm
      have hden : ξ + ξ ^ (2 * q) ≠ 0 := hA_rec.symm ▸ hA0
      have hp1Xi_eq : p1Xi q ξ = p := by
        rw [p1Xi_def, hA_rec]; exact mul_div_cancel_right₀ p hA0
      have hξ1 : ξ ≠ 1 := by
        intro h1
        exact hden (by rw [h1, one_pow, CharTwo.add_self_eq_zero])
      have hN1 : ξ ^ (q + 1) ≠ 1 := by
        intro h1
        apply hpq
        rw [← hp1Xi_eq, p1Xi_pow_q_add_self_add_one hq hm hcard hden, h1,
          CharTwo.add_self_eq_zero, mul_zero, zero_div]
      exact ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ0, hξ1, hden, hN1⟩, hp1Xi_eq⟩
    · intro ξ hξ
      rcases (Finset.mem_filter.mp hξ).2 with ⟨hξ0, _, hden, _⟩
      rw [vP_p1Xi_eq_v1Xi hq hm hcard hξ0 hden]
  have hsplit := Finset.sum_filter_add_sum_filter_not S₁
    (fun ξ : F ↦ (ξ + 1) ^ (q + 1) ≠ 1)
    (fun ξ : F ↦ stdAddChar₂ E_q (v1Xi hq hm hcard ξ))
  have hfilter_off : S₁.filter (fun ξ : F ↦ (ξ + 1) ^ (q + 1) ≠ 1) = offDiagXiFinset F q := by
    ext ξ; simp only [S₁, mem_offDiagXiFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  let S₁' := S₁.filter (fun ξ : F ↦ ¬(ξ + 1) ^ (q + 1) ≠ 1)
  have hS₁'_eq : S₁' = Finset.univ.filter (fun ξ : F ↦ ξ ≠ 0 ∧ (ξ + 1) ^ (q + 1) = 1) := by
    ext ξ
    simp only [S₁', S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    refine ⟨fun ⟨⟨hξ0, _⟩, hN2⟩ ↦ ⟨hξ0, hN2⟩, fun ⟨hξ0, hN2⟩ ↦ ?_⟩
    have hξ1 : ξ ≠ 1 := by
      rintro rfl
      rw [CharTwo.add_self_eq_zero, zero_pow (Nat.succ_ne_zero q)] at hN2
      exact zero_ne_one hN2
    have hden : ξ + ξ ^ (2 * q) ≠ 0 :=
      add_pow_two_mul_q_ne_zero_of_even hq hm heven hcard hξ0 hξ1
    have hN1 : ξ ^ (q + 1) ≠ 1 := by
      intro hN1
      let u := ξ + 1
      have hu_uc : u ∈ unitCircleFinset F q := mem_unitCircleFinset_iff.mpr hN2
      have hu_q : u ^ q = u⁻¹ := pow_q_eq_inv_of_mem_unitCircleFinset hu_uc
      have hu0 : u ≠ 0 := ne_zero_of_mem_unitCircleFinset hu_uc
      have hu_add : u + 1 = ξ := by
        dsimp [u]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hξ_norm : (u + 1) ^ (q + 1) = u + u⁻¹ := by
        rw [pow_succ _ q, add_pow_q hq hm hcard, hu_q, one_pow]
        calc (u⁻¹ + 1) * (u + 1) = (u⁻¹ * u + 1) + (u + u⁻¹) := by ring
          _ = u + u⁻¹ := by rw [inv_mul_cancel₀ hu0, CharTwo.add_self_eq_zero, zero_add]
      rw [hu_add] at hξ_norm
      have hu_quad : u ^ 2 + u + 1 = 0 := by
        apply mul_left_cancel₀ hu0
        calc u * (u ^ 2 + u + 1) = u ^ 2 * (u + u⁻¹ + 1) + u * (1 - u * u⁻¹) := by ring
          _ = u * 0 := by
              rw [← hξ_norm, hN1, mul_inv_cancel₀ hu0, sub_self, CharTwo.add_self_eq_zero,
                mul_zero, mul_zero, add_zero]
      have hu3 : u ^ 3 = 1 := by
        apply CharTwo.add_eq_zero.mp
        calc u ^ 3 + 1 = (u + 1) * (u ^ 2 + u + 1) - ((u ^ 2 + u ^ 2) + (u + u)) := by ring
          _ = 0 := by
              rw [hu_quad, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
                mul_zero, add_zero, sub_self]
      rcases (hq ▸ three_dvd_pow_two_sub_one_of_even heven : 3 ∣ q - 1) with ⟨k, hk⟩
      have hu_fq : u ∈ fqUnitsFinset F q := by
        rw [mem_fqUnitsFinset_iff, hk, pow_mul, hu3, one_pow]
      have hu1 : u = 1 :=
        eq_one_of_mem_fqUnitsFinset_of_mem_unitCircleFinset hq hm hcard hu_fq hu_uc
      exact hξ0 (by rw [← hu_add, hu1, CharTwo.add_self_eq_zero])
    exact ⟨⟨hξ0, hξ1, hden, hN1⟩, hN2⟩
  have hS₁'_card : S₁'.card = q := by
    have h1_uc : (1 : F) ∈ unitCircleFinset F q := one_mem_unitCircleFinset
    have hcard_uc : ((unitCircleFinset F q).erase 1).card = q := by
      rw [Finset.card_erase_of_mem h1_uc, card_unitCircleFinset hcard, Nat.add_sub_cancel]
    rw [← hcard_uc, hS₁'_eq]
    refine Finset.card_bij (fun ξ _ ↦ ξ + 1) ?_ ?_ ?_
    · intro ξ hξ
      rcases (Finset.mem_filter.mp hξ).2 with ⟨hξ0, hN2⟩
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hξ0 ((add_left_inj 1).mp (by simpa using h)),
          mem_unitCircleFinset_iff.mpr hN2⟩
    · intro ξ₁ _ ξ₂ _ h; exact (add_left_inj 1).mp h
    · intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hu1, hu_uc⟩
      have hu1' : u + 1 ≠ 0 := fun h ↦ hu1 (CharTwo.add_eq_zero.mp h)
      have hu_add : u + 1 + 1 = u := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      refine ⟨u + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1', ?_⟩, hu_add⟩
      rw [hu_add]; exact mem_unitCircleFinset_iff.mp hu_uc
  have hS₁'_sum :
      ∑ ξ ∈ S₁', stdAddChar₂ E_q (v1Xi hq hm hcard ξ) = (q : ℂ) := by
    have hconst : ∀ ξ ∈ S₁', stdAddChar₂ E_q (v1Xi hq hm hcard ξ) = 1 := by
      intro ξ hξ
      rcases (Finset.mem_filter.mp hξ).1 |> Finset.mem_filter.mp with ⟨_, hξ0, _, hden, hN1⟩
      have hN2 : (ξ + 1) ^ (q + 1) = 1 := not_not.mp (Finset.mem_filter.mp hξ).2
      let u := ξ + 1
      have hu_uc : u ∈ unitCircleFinset F q := mem_unitCircleFinset_iff.mpr hN2
      have hu_q : u ^ q = u⁻¹ := pow_q_eq_inv_of_mem_unitCircleFinset hu_uc
      have hu0 : u ≠ 0 := ne_zero_of_mem_unitCircleFinset hu_uc
      have hu_add : u + 1 = ξ := by
        dsimp [u]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hT_eq : xiTrace q ξ = u + u⁻¹ := by
        rw [← hu_add, xiTrace_def, add_pow_q hq hm hcard, hu_q, one_pow]
        calc u⁻¹ + 1 + (u + 1) = u + u⁻¹ + (1 + 1) := by ring
          _ = u + u⁻¹ := by rw [CharTwo.add_self_eq_zero, add_zero]
      have hN1_eq : xiNorm1 q ξ = xiTrace q ξ := by
        rw [hT_eq, ← hu_add, xiNorm1_def, pow_succ _ q, add_pow_q hq hm hcard, hu_q, one_pow]
        calc (u⁻¹ + 1) * (u + 1) = (u⁻¹ * u + 1) + (u + u⁻¹) := by ring
          _ = u + u⁻¹ := by rw [inv_mul_cancel₀ hu0, CharTwo.add_self_eq_zero, zero_add]
      have hv1_one : v1Xi hq hm hcard ξ = 1 := by
        rw [← vP_p1Xi_eq_v1Xi hq hm hcard hξ0 hden]
        ext
        change vPVal q (p1Xi q ξ) = 1
        rw [vPVal_p1Xi_eq_v1XiVal hq hm hcard hξ0 hden, v1XiVal_def, ← hN1_eq, xiNorm2_def,
          hN2, mul_one]
        have hden_ne : xiNorm1 q ξ * (xiNorm1 q ξ + 1) ^ 2 ≠ 0 := by
          rw [xiNorm1_def]
          exact mul_ne_zero (pow_ne_zero (q + 1) hξ0)
            (pow_ne_zero 2 fun h ↦ hN1 (CharTwo.add_eq_zero.mp h))
        rw [div_eq_one_iff_eq hden_ne, add_sq_charTwo, one_pow]
        ring
      rw [hv1_one, stdAddChar₂_one_of_even hq heven (card_fqSubfield hq hm hcard)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hS₁'_card, nsmul_eq_mul, mul_one]
  rw [hfilter_off] at hsplit
  change _ + ∑ ξ ∈ S₁', stdAddChar₂ E_q (v1Xi hq hm hcard ξ) = _ at hsplit
  rw [hS₁'_sum, hbij_S₁, sum_validPFinset_stdAddChar₂ hq hm hcard,
    diffTableCount_nihoPowerFun_one_one hq hm heven hcard] at hsplit
  linear_combination hsplit

end OffDiagPairBijection

/-! ### Part 4: Master reduction of `sameDiffPairs F q` to character sums over `offDiagXiFinset` -/

section MasterPairReduction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q m : ℕ}

/-- **Master pair-count reduction**: for $q = 2^m$ ($m \ge 1$) and $|F| = q^2$, the number of pairs
$(x, y) \in F^2$ satisfying $g(x) = g(y)$ reduces to $\delta_F(1, 1)^2$, the diagonal contribution
$2(q^2 - \delta_F(1, 1))$, and the character sums of $\psi_q(v_1(\xi))$, $\psi_q(v_2(\xi))$, and
$\psi_q(v_1(\xi) + v_2(\xi))$ over $\xi \in \mathrm{offDiagXiFinset}\ F\ q$. -/
theorem sameDiffPairs_eq_offDiagXiFinset_charSum
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    (sameDiffPairs F q : ℂ) =
      (Function.diffTableCount (nihoPowerFun F q) 1 1 : ℂ) ^ 2 +
      2 * ((q : ℂ) ^ 2 - (Function.diffTableCount (nihoPowerFun F q) 1 1 : ℂ)) +
      ((offDiagXiFinset F q).card : ℂ) -
      (∑ ξ ∈ offDiagXiFinset F q,
        stdAddChar₂ (fqSubfield F q m hq hm hcard) (v1Xi hq hm hcard ξ)) -
      (∑ ξ ∈ offDiagXiFinset F q,
        stdAddChar₂ (fqSubfield F q m hq hm hcard) (v2Xi hq hm hcard ξ)) +
      (∑ ξ ∈ offDiagXiFinset F q,
        stdAddChar₂ (fqSubfield F q m hq hm hcard)
          (v1Xi hq hm hcard ξ + v2Xi hq hm hcard ξ)) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let E_q := fqSubfield F q m hq hm hcard
  let S : Finset (F × F) :=
    Finset.univ.filter fun x : F × F ↦ nihoDiff q x.1 = nihoDiff q x.2
  have hsplit_S := Finset.card_filter_add_card_filter_not
    (s := S) (fun x : F × F ↦ nihoDiff q x.1 = 1)
  have hS_one :
      (S.filter fun x : F × F ↦ nihoDiff q x.1 = 1).card =
        (Function.diffTableCount (nihoPowerFun F q) 1 1) ^ 2 := by
    rw [diffTableCount_nihoPowerFun_one_eq_card 1, sq, ← Finset.card_product]
    congr 1; ext ⟨x₁, x₂⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h12, h1⟩ ↦ ⟨h1, h12.symm.trans h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, h1⟩⟩
  let S_ne := S.filter fun x : F × F ↦ ¬nihoDiff q x.1 = 1
  let P_pairs : Finset (F × F) :=
    (validPFinset F q ×ˢ validPFinset F q).filter fun p : F × F ↦ hMap q p.1 = hMap q p.2
  have hmaps_P : ∀ x ∈ S_ne, (wMap q x.1, wMap q x.2) ∈ P_pairs := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hx1_ne⟩
    have hxy : nihoDiff q x.1 = nihoDiff q x.2 := (Finset.mem_filter.mp hxS).2
    have hx2_ne : nihoDiff q x.2 ≠ 1 := hxy ▸ hx1_ne
    have hnot1 : x.1 ∉ fqFinset F q := ((nihoDiff_ne_one_iff hq hm hcard).mp hx1_ne).1
    have hnot2 : x.2 ∉ fqFinset F q := ((nihoDiff_ne_one_iff hq hm hcard).mp hx2_ne).1
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨wMap_mem_validPFinset_of_nihoDiff_ne_one hq hm hcard hx1_ne,
          wMap_mem_validPFinset_of_nihoDiff_ne_one hq hm hcard hx2_ne⟩, ?_⟩
    rw [← nihoDiff_add_one_eq_hMap_wMap hq hm hcard hnot1,
      ← nihoDiff_add_one_eq_hMap_wMap hq hm hcard hnot2, hxy]
  have hS_ne_C :
      (S_ne.card : ℂ) =
        ∑ p ∈ P_pairs,
          (1 - stdAddChar₂ E_q (vP hq hm hcard p.1)) *
            (1 - stdAddChar₂ E_q (vP hq hm hcard p.2)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_P, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hh_eq⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
    rcases mem_validPFinset_iff.mp hp1 with ⟨hp1_0, hp1_1, hp1_q⟩
    rcases mem_validPFinset_iff.mp hp2 with ⟨hp2_0, hp2_1, hp2_q⟩
    have hfib_prod :
        (S_ne.filter fun x : F × F ↦ (wMap q x.1, wMap q x.2) = p).card =
          (Finset.univ.filter fun x₁ : F ↦ x₁ ∉ fqFinset F q ∧ wMap q x₁ = p.1).card *
            (Finset.univ.filter fun x₂ : F ↦ x₂ ∉ fqFinset F q ∧ wMap q x₂ = p.2).card := by
      rw [← Finset.card_product]
      congr 1; ext ⟨x₁, x₂⟩
      simp only [S_ne, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.ext_iff]
      constructor
      · rintro ⟨⟨hdiff_eq, hx1_ne⟩, hw1, hw2⟩
        have hx2_ne : nihoDiff q x₂ ≠ 1 := hdiff_eq ▸ hx1_ne
        exact ⟨⟨((nihoDiff_ne_one_iff hq hm hcard).mp hx1_ne).1, hw1⟩,
          ⟨((nihoDiff_ne_one_iff hq hm hcard).mp hx2_ne).1, hw2⟩⟩
      · rintro ⟨⟨hnot1, hw1⟩, ⟨hnot2, hw2⟩⟩
        have hx1_ne : nihoDiff q x₁ ≠ 1 :=
          (nihoDiff_ne_one_iff hq hm hcard).mpr ⟨hnot1, hw1 ▸ hp1_1⟩
        have hdiff_eq : nihoDiff q x₁ = nihoDiff q x₂ := by
          apply (add_left_inj 1).mp
          rw [nihoDiff_add_one_eq_hMap_wMap hq hm hcard hnot1,
            nihoDiff_add_one_eq_hMap_wMap hq hm hcard hnot2, hw1, hw2, hh_eq]
        exact ⟨⟨hdiff_eq, hx1_ne⟩, hw1, hw2⟩
    rw [hfib_prod, Nat.cast_mul,
      card_filter_notMem_fqFinset_wMap_eq hq hm hcard hp1_0 hp1_q,
      card_filter_notMem_fqFinset_wMap_eq hq hm hcard hp2_0 hp2_q]
  have hsplit_P := Finset.sum_filter_add_sum_filter_not P_pairs
    (fun p : F × F ↦ p.1 = p.2)
    (fun p : F × F ↦
      (1 - stdAddChar₂ E_q (vP hq hm hcard p.1)) *
        (1 - stdAddChar₂ E_q (vP hq hm hcard p.2)))
  have hP_diag :
      (∑ p ∈ P_pairs.filter (fun p : F × F ↦ p.1 = p.2),
        (1 - stdAddChar₂ E_q (vP hq hm hcard p.1)) *
          (1 - stdAddChar₂ E_q (vP hq hm hcard p.2))) =
        2 * ((q : ℂ) ^ 2 - (Function.diffTableCount (nihoPowerFun F q) 1 1 : ℂ)) := by
    rw [← sum_validPFinset_one_sub_stdAddChar₂ hq hm hcard, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun p₁ _ ↦ (p₁, p₁)) ?_ ?_ ?_ ?_
    · intro p₁ hp₁
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₁⟩, rfl⟩, rfl⟩
    · intro p₁ _ p₂ _ h; exact congrArg Prod.fst h
    · rintro ⟨p₁, p₂⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp12⟩
      exact ⟨p₁, (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1, Prod.ext rfl hp12⟩
    · intro p₁ _
      have hsq : (stdAddChar₂ E_q (vP hq hm hcard p₁)) ^ 2 = 1 :=
        stdAddChar₂_apply_sq (vP hq hm hcard p₁)
      linear_combination -hsq
  have hP_off_filter :
      P_pairs.filter (fun p : F × F ↦ ¬p.1 = p.2) =
        (validPFinset F q ×ˢ validPFinset F q).filter
          (fun p : F × F ↦ p.1 ≠ p.2 ∧ hMap q p.1 = hMap q p.2) := by
    ext p; simp only [P_pairs, Finset.mem_filter, and_assoc, and_comm]
  have hP_off :
      (∑ p ∈ P_pairs.filter (fun p : F × F ↦ ¬p.1 = p.2),
        (1 - stdAddChar₂ E_q (vP hq hm hcard p.1)) *
          (1 - stdAddChar₂ E_q (vP hq hm hcard p.2))) =
        ((offDiagXiFinset F q).card : ℂ) -
          (∑ ξ ∈ offDiagXiFinset F q, stdAddChar₂ E_q (v1Xi hq hm hcard ξ)) -
          (∑ ξ ∈ offDiagXiFinset F q, stdAddChar₂ E_q (v2Xi hq hm hcard ξ)) +
          (∑ ξ ∈ offDiagXiFinset F q,
            stdAddChar₂ E_q (v1Xi hq hm hcard ξ + v2Xi hq hm hcard ξ)) := by
    rw [hP_off_filter, sum_offDiagValidP_eq_sum_offDiagXiFinset hq hm hcard]
    have hcongr :
        (∑ ξ ∈ offDiagXiFinset F q,
          (1 - stdAddChar₂ E_q (vP hq hm hcard (p1Xi q ξ))) *
            (1 - stdAddChar₂ E_q (vP hq hm hcard (p2Xi q ξ)))) =
        ∑ ξ ∈ offDiagXiFinset F q,
          ((1 : ℂ) - stdAddChar₂ E_q (v1Xi hq hm hcard ξ) -
            stdAddChar₂ E_q (v2Xi hq hm hcard ξ) +
            stdAddChar₂ E_q (v1Xi hq hm hcard ξ + v2Xi hq hm hcard ξ)) := by
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      rcases mem_offDiagXiFinset_iff.mp hξ with ⟨hξ0, hξ1, hden, _, _⟩
      rw [vP_p1Xi_eq_v1Xi hq hm hcard hξ0 hden, vP_p2Xi_eq_v2Xi hq hm hcard hξ1 hden,
        stdAddChar₂_add]
      ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsame_C :
      (sameDiffPairs F q : ℂ) =
        ((Function.diffTableCount (nihoPowerFun F q) 1 1 : ℂ) ^ 2) + (S_ne.card : ℂ) := by
    rw [sameDiffPairs_def]
    change (S.card : ℂ) = _
    rw [hS_one] at hsplit_S
    exact_mod_cast hsplit_S.symm
  rw [hsame_C, hS_ne_C, ← hsplit_P, hP_diag, hP_off]
  ring

end MasterPairReduction

end Papers.arxiv_2604_13967

end
