module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Maniyar, "Enumeration of $n$-plexes",
   arXiv:2601.04258v1, https://arxiv.org/abs/2601.04258. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04258.Defs

import Mathlib.Tactic.FinCases

/-!
# Counting Polynomial and Cycle-Index Enumeration of Simplicial $n$-Plexes

This module formalizes the $n$-plex counting polynomial $s_p^n(x)$, the total isomorphism-class
count $s_p^n$, the Pólya–Harary cycle-index specialization theorem on the symmetric
$(n + 1)$-group $S_p^{(n+1)}$, evaluation at $x = 1$ ($y_i = 2$), complement duality of counting
polynomials, degenerate-order identities, and boundary witnesses from Sections 1 and 3 of Arjun
Maniyar, *Enumeration of $n$-plexes* (`arXiv:2601.04258v1`), under standard Lean axioms:

1. **Counting invariants**: `nPlexClassSimplices`, `nPlexCountWithSimplices` ($s_{p,k}^n$),
   `nPlexCountingPoly` ($s_p^n(x)$), and `nPlexCount` ($s_p^n$).
2. **Cycle-index enumeration**: `thm_n_plexes` expressing $s_p^n(x) = Z(S_p^{(n+1)}, 1 + x)$ on
   `symRGroup p (n + 1)` for all $p : \mathbb{N}$ and $1 \le n$, together with its full
   symmetric-group counterpart `nPlexCountingPoly_eq_cycleIndexSubst`, coefficient extraction
   (`coeff_nPlexCountingPoly`, `nPlexCountWithSimplices_eq_coeff_symRGroup`), evaluation at $x = 1$
   (`nPlexCount_eq_eval_one_countingPoly`, `nPlexCount_eq_sum_nPlexCountWithSimplices`), direct
   cycle-index evaluation at $y_i = 2$ (`nPlexCount_eq_eval_two_symRGroup`,
   `nPlexCount_eq_eval_two_cycleIndex`), and complement duality (`nPlexCountingPoly_eq_of_add_eq`,
   `nPlexCount_eq_of_add_eq`).
3. **Degenerate range and concrete/sharpness witnesses**: `nPlexCountingPoly_eq_one_of_lt` and
   `nPlexCount_eq_one_of_lt` for $p < n + 1$, concrete $S_3$ simple-graph verification
   (`nPlexCountingPoly_three_one`, `nPlexCount_three_one`), and sharpness of $1 \le n$ at
   $(p, n) = (1, 0)$ (`nPlexCountingPoly_one_zero`, `nPlexCountingPoly_one_zero_ne`,
   `nPlexCountingPoly_one_zero_ne_symRGroup`).

## Main declarations

- `Papers.arxiv_2601_04258.nPlexClassSimplices`, `nPlexCountWithSimplices`, `nPlexCountingPoly`,
  `nPlexCount`
- `Papers.arxiv_2601_04258.thm_n_plexes`, `nPlexCountingPoly_eq_cycleIndexSubst`,
  `coeff_nPlexCountingPoly`, `nPlexCountWithSimplices_eq_coeff_symRGroup`
- `Papers.arxiv_2601_04258.nPlexCount_eq_eval_one_countingPoly`,
  `nPlexCount_eq_sum_nPlexCountWithSimplices`, `nPlexCount_eq_eval_two_symRGroup`,
  `nPlexCount_eq_eval_two_cycleIndex`
- `Papers.arxiv_2601_04258.nPlexCountingPoly_eq_of_add_eq`, `nPlexCount_eq_of_add_eq`,
  `nPlexCountingPoly_eq_one_of_lt`, `nPlexCount_eq_one_of_lt`
- `Papers.arxiv_2601_04258.nPlexCountingPoly_three_one`, `nPlexCount_three_one`,
  `nPlexCountingPoly_one_zero`, `nPlexCountingPoly_one_zero_ne`,
  `nPlexCountingPoly_one_zero_ne_symRGroup`

## Source correspondence

Source file: `main.tex` (`arXiv:2601.04258v1`):

- `main.tex:68` (counting polynomial $s_p^n(x) = \sum_k s_{p,k}^n x^k$): `nPlexClassSimplices`,
  `nPlexCountWithSimplices`, `nPlexCountingPoly`, `nPlexCountingPoly_eq_sum`,
  `coeff_nPlexCountingPoly`.
- `main.tex:91–95`, Theorem 1.1: `thm_n_plexes` (generalized to all
  $p : \mathbb{N}$ on `symRGroup p (n + 1)` without needing $n + 1 \le p$),
  `nPlexCountingPoly_eq_cycleIndexSubst`, `nPlexCountWithSimplices_eq_coeff_symRGroup`.
- `main.tex:96` and `main.tex:131–134` (evaluating $s_p^n = s_p^n(1)$ by substituting $y_i = 2$ in
  $Z(S_p^{(n+1)})$): `nPlexCount`, `nPlexCount_eq_eval_one_countingPoly`,
  `nPlexCount_eq_sum_nPlexCountWithSimplices`, `nPlexCount_eq_eval_two_symRGroup`,
  `nPlexCount_eq_eval_two_cycleIndex`.
- `main.tex:85–87` combined with Theorem 1.1 (complement symmetry $s_p^n(x) = s_p^m(x)$ when
  $(n + 1) + (m + 1) = p$): `nPlexCountingPoly_eq_of_add_eq`, `nPlexCount_eq_of_add_eq`.

## Formalization Notes

- In `main.tex:91–95`, the formula $s_p^n(x) = Z(S_p^{(n+1)}, 1 + x)$
  requires $1 \le n$: at $n = 0$ and $p = 1$, the unique $0$-plex on one vertex has one
  $0$-simplex so $s_1^0(x) = x$, whereas $Z(S_1^{(1)}, 1 + x) = 1 + x$
  (`nPlexCountingPoly_one_zero`, `nPlexCountingPoly_one_zero_ne`,
  `nPlexCountingPoly_one_zero_ne_symRGroup`). Conversely, the paper's hypothesis $p \ge n + 1$ is
  unnecessary once $1 \le n$, as both sides equal $1$ when $p < n + 1$
  (`nPlexCountingPoly_eq_one_of_lt`).
-/

public section

namespace Papers.arxiv_2601_04258

/-! ### 1. Counting polynomial $s_p^n(x)$ and total count $s_p^n$ -/

section CountingPolynomial

/-- Finiteness of `NPlex n V` whenever `V` is finite. -/
private theorem finite_nPlex (n : ℕ) (V : Type*) [Finite V] : Finite (NPlex n V) := by
  classical
  let _ := Fintype.ofFinite V
  refine Finite.of_injective
    (fun K : NPlex n V ↦ (Finset.univ : Finset (Finset V)).filter (· ∈ K.toComplex))
    fun K L h ↦ ?_
  refine NPlex.ext_faces fun s ↦ ?_
  have hmem := Finset.ext_iff.mp h s
  simpa using hmem

/-- The common number of `n`-simplices shared by all `n`-plexes in an isomorphism class. -/
noncomputable def nPlexClassSimplices {n : ℕ} {V : Type*} [Fintype V] :
    Quotient (NPlex.isIsoSetoid n V) → ℕ :=
  Quotient.lift NPlex.numNSimplices fun _ _ h ↦
    (NPlex.isIso_iff.mp (NPlex.isIsoSetoid_equiv_iff.mp h)).elim fun φ ↦ φ.numNSimplices_eq

/-- Definitional unfolding of `nPlexClassSimplices`. -/
theorem nPlexClassSimplices_def {n : ℕ} {V : Type*} [Fintype V] :
    (nPlexClassSimplices (n := n) (V := V)) =
      Quotient.lift NPlex.numNSimplices fun _ _ h ↦
        (NPlex.isIso_iff.mp (NPlex.isIsoSetoid_equiv_iff.mp h)).elim
          fun φ ↦ φ.numNSimplices_eq := by rfl

/-- Evaluating `nPlexClassSimplices` on the isomorphism class of `K`. -/
@[simp]
theorem nPlexClassSimplices_mk {n : ℕ} {V : Type*} [Fintype V] (K : NPlex n V) :
    nPlexClassSimplices (Quotient.mk (NPlex.isIsoSetoid n V) K) = K.numNSimplices := by rfl

/-- Every isomorphism class of `n`-plexes on `V` has at most `(|V|).choose (n + 1)` simplices of
dimension `n`. -/
theorem nPlexClassSimplices_le_choose {n : ℕ} {V : Type*} [Fintype V]
    (C : Quotient (NPlex.isIsoSetoid n V)) :
    nPlexClassSimplices C ≤ (Fintype.card V).choose (n + 1) := by
  induction C using Quotient.inductionOn with
  | h K => exact K.numNSimplices_le_choose

/-- `nPlexIsoQuotientEquiv` preserves simplex and hyperedge counts. -/
@[simp]
theorem nPlexClassSimplices_nPlexIsoQuotientEquiv {n : ℕ} (hn : 1 ≤ n) {V : Type*}
    [Fintype V] [DecidableEq V] (C : Quotient (NPlex.isIsoSetoid n V)) :
    MulAction.uniformHypergraphEdgeCount (nPlexIsoQuotientEquiv n hn V C) =
      nPlexClassSimplices C := by
  induction C using Quotient.inductionOn with
  | h K =>
    rw [nPlexIsoQuotientEquiv_mk, MulAction.uniformHypergraphEdgeCount_mk,
      numNSimplices_nPlexEquivUniformHypergraph, nPlexClassSimplices_mk]

/-- The number $s_{p,k}^n$ of isomorphism classes of $n$-plexes on $p$ points having $k$ simplices
of dimension $n$. -/
noncomputable def nPlexCountWithSimplices (p n k : ℕ) : ℕ :=
  Nat.card {C : Quotient (NPlex.isIsoSetoid n (Fin p)) // nPlexClassSimplices C = k}

/-- Definitional unfolding of `nPlexCountWithSimplices p n k`. -/
theorem nPlexCountWithSimplices_def (p n k : ℕ) :
    nPlexCountWithSimplices p n k =
      Nat.card {C : Quotient (NPlex.isIsoSetoid n (Fin p)) // nPlexClassSimplices C = k} := by
  rfl

/-- `nPlexCountWithSimplices p n k` vanishes when `p.choose (n + 1) < k`. -/
theorem nPlexCountWithSimplices_eq_zero_of_lt {p n k : ℕ} (hk : p.choose (n + 1) < k) :
    nPlexCountWithSimplices p n k = 0 := by
  rw [nPlexCountWithSimplices_def]
  have : IsEmpty {C : Quotient (NPlex.isIsoSetoid n (Fin p)) // nPlexClassSimplices C = k} :=
    ⟨fun ⟨C, _⟩ ↦ by
      have hle : nPlexClassSimplices C ≤ p.choose (n + 1) := by
        simpa using nPlexClassSimplices_le_choose C
      omega⟩
  exact Nat.card_of_isEmpty

/-- The counting polynomial $s_p^n(x) = \sum_{k=0}^{\binom{p}{n+1}} s_{p,k}^n x^k$ for $n$-plexes
of order $p$. -/
noncomputable def nPlexCountingPoly (p n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (p.choose (n + 1) + 1),
    (nPlexCountWithSimplices p n k : ℚ) • Polynomial.X ^ k

/-- Definitional unfolding of `nPlexCountingPoly p n`. -/
theorem nPlexCountingPoly_def (p n : ℕ) :
    nPlexCountingPoly p n =
      ∑ k ∈ Finset.range (p.choose (n + 1) + 1),
        (nPlexCountWithSimplices p n k : ℚ) • Polynomial.X ^ k := by rfl

/-- The counting polynomial $s_p^n(x)$ equals $\sum_C x^{n(C)}$ over all isomorphism classes
$C$ of $n$-plexes on `Fin p`. -/
theorem nPlexCountingPoly_eq_sum (p n : ℕ)
    [Fintype (Quotient (NPlex.isIsoSetoid n (Fin p)))] :
    nPlexCountingPoly p n =
      ∑ C : Quotient (NPlex.isIsoSetoid n (Fin p)),
        (Polynomial.X : Polynomial ℚ) ^ nPlexClassSimplices C := by
  classical
  rw [nPlexCountingPoly_def]
  have hmaps : ∀ C ∈ (Finset.univ : Finset (Quotient (NPlex.isIsoSetoid n (Fin p)))),
      nPlexClassSimplices C ∈ Finset.range (p.choose (n + 1) + 1) := fun C _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa using nPlexClassSimplices_le_choose C
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.range (p.choose (n + 1) + 1)) (g := nPlexClassSimplices)
    (f := fun C ↦ (Polynomial.X : Polynomial ℚ) ^ nPlexClassSimplices C) hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      (∑ C ∈ Finset.univ.filter (fun C : Quotient (NPlex.isIsoSetoid n (Fin p)) ↦
          nPlexClassSimplices C = k),
        (Polynomial.X : Polynomial ℚ) ^ nPlexClassSimplices C) =
      (Finset.univ.filter (fun C : Quotient (NPlex.isIsoSetoid n (Fin p)) ↦
          nPlexClassSimplices C = k)).card • (Polynomial.X : Polynomial ℚ) ^ k := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [(Finset.mem_filter.mp hC).2]
  rw [hinner, nPlexCountWithSimplices_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Nat.cast_smul_eq_nsmul ℚ]

/-- The total number $s_p^n$ of isomorphism classes of $n$-plexes on $p$ points. -/
noncomputable def nPlexCount (p n : ℕ) : ℕ :=
  Nat.card (Quotient (NPlex.isIsoSetoid n (Fin p)))

/-- Definitional unfolding of `nPlexCount p n`. -/
theorem nPlexCount_def (p n : ℕ) :
    nPlexCount p n = Nat.card (Quotient (NPlex.isIsoSetoid n (Fin p))) := by rfl

end CountingPolynomial

/-! ### 2. Main enumeration theorems, complement duality, and concrete witnesses -/

section MainTheorems

/-- Cycle-index substitution formula for $n$-plexes ($1 \le n$) stated via the action of the full
symmetric group `Equiv.Perm (Fin p)` on `(n + 1)`-subsets: for every $p : \mathbb{N}$,
$s_p^n(x)$ equals `MulAction.cycleIndexSubst (Equiv.Perm (Fin p)) ... (1 + X)`. -/
theorem nPlexCountingPoly_eq_cycleIndexSubst (p n : ℕ) (hn : 1 ≤ n) :
    nPlexCountingPoly p n =
      MulAction.cycleIndexSubst (Equiv.Perm (Fin p))
        (Set.powersetCard (Fin p) (n + 1)) (1 + Polynomial.X) := by
  classical
  have _ : Finite (NPlex n (Fin p)) := finite_nPlex n (Fin p)
  have _ : Finite (TauCeti.UniformHypergraph (n + 1) (Fin p)) :=
    Finite.of_equiv _ (MulAction.uniformHypergraphEquivFunBool (n + 1) (Fin p)).symm
  let _ := Fintype.ofFinite (Quotient (NPlex.isIsoSetoid n (Fin p)))
  let _ := Fintype.ofFinite (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
    TauCeti.UniformHypergraph.isIso_equivalence⟩ :
      Setoid (TauCeti.UniformHypergraph (n + 1) (Fin p))))
  rw [nPlexCountingPoly_eq_sum, MulAction.cycleIndexSubst_perm_powersetCard_one_add_X_eq_sum]
  refine Fintype.sum_equiv (nPlexIsoQuotientEquiv n hn (Fin p)) _ _ fun C ↦ ?_
  rw [nPlexClassSimplices_nPlexIsoQuotientEquiv]

/-- **Cycle-index enumeration of $n$-plexes**: for every order $p : \mathbb{N}$ and dimension
$1 \le n$, the counting polynomial $s_p^n(x)$ for $n$-plexes of order $p$ equals
$Z(S_p^{(n+1)}, 1 + x)$, where $S_p^{(n+1)}$ (`symRGroup p (n + 1)`) is the $(n + 1)$-group of
the symmetric group $S_p$. -/
theorem thm_n_plexes (p n : ℕ) (hn : 1 ≤ n) :
    nPlexCountingPoly p n =
      MulAction.cycleIndexSubst (symRGroup p (n + 1))
        (Set.powersetCard (Fin p) (n + 1)) (1 + Polynomial.X) := by
  rw [nPlexCountingPoly_eq_cycleIndexSubst p n hn, ← cycleIndexSubst_symRGroup_eq]

/-- The $x^k$ coefficient of $s_p^n(x)$ is $s_{p,k}^n$. -/
theorem coeff_nPlexCountingPoly (p n k : ℕ) :
    (nPlexCountingPoly p n).coeff k = (nPlexCountWithSimplices p n k : ℚ) := by
  rw [nPlexCountingPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
    rw [nPlexCountWithSimplices_eq_zero_of_lt hk, Nat.cast_zero]

/-- For $1 \le n$, $s_{p,k}^n$ equals the $x^k$ coefficient of $Z(S_p^{(n+1)}, 1 + x)$. -/
theorem nPlexCountWithSimplices_eq_coeff_symRGroup (p n k : ℕ) (hn : 1 ≤ n) :
    (nPlexCountWithSimplices p n k : ℚ) =
      (MulAction.cycleIndexSubst (symRGroup p (n + 1))
        (Set.powersetCard (Fin p) (n + 1)) (1 + Polynomial.X)).coeff k := by
  rw [← coeff_nPlexCountingPoly, thm_n_plexes p n hn]

/-- Evaluating the counting polynomial $s_p^n(x)$ at $x = 1$ yields the total number $s_p^n$ of
isomorphism classes of $n$-plexes of order $p$. -/
theorem nPlexCount_eq_eval_one_countingPoly (p n : ℕ) :
    (nPlexCount p n : ℚ) = (nPlexCountingPoly p n).eval 1 := by
  classical
  have _ : Finite (NPlex n (Fin p)) := finite_nPlex n (Fin p)
  let _ := Fintype.ofFinite (Quotient (NPlex.isIsoSetoid n (Fin p)))
  rw [nPlexCountingPoly_eq_sum, Polynomial.eval_finsetSum, nPlexCount_def,
    Nat.card_eq_fintype_card]
  simp

/-- The total count $s_p^n$ is the sum of $s_{p,k}^n$ over $0 \le k \le \binom{p}{n+1}$. -/
theorem nPlexCount_eq_sum_nPlexCountWithSimplices (p n : ℕ) :
    nPlexCount p n =
      ∑ k ∈ Finset.range (p.choose (n + 1) + 1), nPlexCountWithSimplices p n k := by
  have hq :
      (nPlexCount p n : ℚ) =
        ∑ k ∈ Finset.range (p.choose (n + 1) + 1), (nPlexCountWithSimplices p n k : ℚ) := by
    rw [nPlexCount_eq_eval_one_countingPoly, nPlexCountingPoly_def, Polynomial.eval_finsetSum]
    simp [Polynomial.smul_eq_C_mul]
  exact_mod_cast hq

/-- For $1 \le n$, the total number $s_p^n$ of $n$-plexes of order $p$ equals the cycle index of
`Equiv.Perm (Fin p)` on `(n + 1)`-subsets evaluated at $y_i = 2$. -/
theorem nPlexCount_eq_eval_two_cycleIndex (p n : ℕ) (hn : 1 ≤ n) :
    (nPlexCount p n : ℚ) =
      MvPolynomial.eval (fun _ : ℕ+ ↦ (2 : ℚ))
        (MulAction.cycleIndex (Equiv.Perm (Fin p)) (Set.powersetCard (Fin p) (n + 1))) := by
  rw [nPlexCount_eq_eval_one_countingPoly, nPlexCountingPoly_eq_cycleIndexSubst p n hn,
    MulAction.eval_one_cycleIndexSubst]
  have heval : (1 + Polynomial.X : Polynomial ℚ).eval 1 = 2 := by
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]; norm_num
  have hmap : algebraMap ℚ ℚ = RingHom.id ℚ := rfl
  simp only [heval, hmap, MvPolynomial.map_id]

/-- For $1 \le n$, the total number $s_p^n$ of $n$-plexes of order $p$ equals the cycle index
$Z(S_p^{(n+1)})$ (`symRGroup p (n + 1)`) evaluated at $y_i = 2$ for every variable $y_i$. -/
theorem nPlexCount_eq_eval_two_symRGroup (p n : ℕ) (hn : 1 ≤ n) :
    (nPlexCount p n : ℚ) =
      MvPolynomial.eval (fun _ : ℕ+ ↦ (2 : ℚ))
        (MulAction.cycleIndex (symRGroup p (n + 1)) (Set.powersetCard (Fin p) (n + 1))) := by
  rw [nPlexCount_eq_eval_two_cycleIndex p n hn, ← cycleIndex_symRGroup_eq]

/-- Complement duality for counting polynomials: when $1 \le n$, $1 \le m$, and
$(n + 1) + (m + 1) = p$, $s_p^n(x) = s_p^m(x)$. -/
theorem nPlexCountingPoly_eq_of_add_eq {p n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hadd : (n + 1) + (m + 1) = p) :
    nPlexCountingPoly p n = nPlexCountingPoly p m := by
  have hsub : p - (n + 1) = m + 1 := by omega
  have hle : n + 1 ≤ p := by omega
  rw [thm_n_plexes p n hn, thm_n_plexes p m hm, cycleIndexSubst_symRGroup_compl hle, hsub]

/-- Complement duality for total $n$-plex counts: when $1 \le n$, $1 \le m$, and
$(n + 1) + (m + 1) = p$, $s_p^n = s_p^m$. -/
theorem nPlexCount_eq_of_add_eq {p n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hadd : (n + 1) + (m + 1) = p) :
    nPlexCount p n = nPlexCount p m := by
  have hq : (nPlexCount p n : ℚ) = (nPlexCount p m : ℚ) := by
    rw [nPlexCount_eq_eval_one_countingPoly, nPlexCount_eq_eval_one_countingPoly,
      nPlexCountingPoly_eq_of_add_eq hn hm hadd]
  exact_mod_cast hq

/-- When $1 \le n$ and $p < n + 1$, there are no $(n + 1)$-subsets of `Fin p`, so the counting
polynomial $s_p^n(x)$ equals $1$. -/
theorem nPlexCountingPoly_eq_one_of_lt (p n : ℕ) (hn : 1 ≤ n) (hp : p < n + 1) :
    nPlexCountingPoly p n = 1 := by
  have : IsEmpty (Set.powersetCard (Fin p) (n + 1)) :=
    ⟨fun s ↦ by
      have hcard : s.1.card ≤ p := by
        simpa [Fintype.card_fin] using Finset.card_le_univ s.1
      have hmem : s.1.card = n + 1 := s.2
      omega⟩
  rw [nPlexCountingPoly_eq_cycleIndexSubst p n hn, MulAction.cycleIndexSubst_def,
    MulAction.cycleIndex_of_isEmpty, MvPolynomial.eval₂_one]

/-- When $1 \le n$ and $p < n + 1$, there is a unique isomorphism class of $n$-plexes of order $p$
($s_p^n = 1$). -/
theorem nPlexCount_eq_one_of_lt (p n : ℕ) (hn : 1 ≤ n) (hp : p < n + 1) :
    nPlexCount p n = 1 := by
  have hq : (nPlexCount p n : ℚ) = 1 := by
    rw [nPlexCount_eq_eval_one_countingPoly, nPlexCountingPoly_eq_one_of_lt p n hn hp,
      Polynomial.eval_one]
  exact_mod_cast hq

/-- Concrete witness: the counting polynomial for $1$-plexes (simple graphs) of order $3$ is
$s_3^1(x) = 1 + x + x^2 + x^3$. -/
theorem nPlexCountingPoly_three_one :
    nPlexCountingPoly 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [nPlexCountingPoly_eq_cycleIndexSubst 3 1 le_rfl]
  exact MulAction.cycleIndexSubst_perm_fin_three_powersetCard_two

/-- Concrete witness: the total number of $1$-plexes (simple graphs) of order $3$ is $s_3^1 = 4$.
-/
theorem nPlexCount_three_one : nPlexCount 3 1 = 4 := by
  have hq : (nPlexCount 3 1 : ℚ) = 4 := by
    rw [nPlexCount_eq_eval_one_countingPoly, nPlexCountingPoly_three_one]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
    norm_num
  exact_mod_cast hq

/-- For $n = 0$ and $p = 1$, the counting polynomial is $s_1^0(x) = x$. -/
theorem nPlexCountingPoly_one_zero : nPlexCountingPoly 1 0 = Polynomial.X := by
  have huniq_nplex : ∀ K L : NPlex 0 (Fin 1), K = L := fun K L ↦ by
    refine NPlex.ext_faces fun s ↦ ?_
    have hfin : ∀ M : NPlex 0 (Fin 1), s ∈ M.toComplex ↔ s = {0} := fun M ↦ by
      refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ M.toComplex.singleton_mem 0⟩
      have hne : s.Nonempty := (M.toComplex.isRelLowerSet_faces hs).1
      have hsub : s ⊆ {0} := by
        intro x _
        fin_cases x
        simp
      exact (Finset.subset_singleton_iff.mp hsub).resolve_left hne.ne_empty
    rw [hfin K, hfin L]
  have hbot : IsNPlex 0 (⊥ : AbstractSimplicialComplex (Fin 1)) := by
    refine isNPlex_iff.mpr ⟨fun s hs ↦ ?_, fun s hsmax ↦ ?_⟩
    · rcases hs with ⟨v, rfl⟩
      simp
    · rcases hsmax.mem with ⟨v, rfl⟩
      exact Or.inr (Finset.card_singleton v)
  let K0 : NPlex 0 (Fin 1) := ⟨⊥, hbot⟩
  let Q := Quotient (NPlex.isIsoSetoid 0 (Fin 1))
  have : Subsingleton Q :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun K L ↦ congrArg _ (huniq_nplex K L)⟩
  have : Nonempty Q := ⟨Quotient.mk (NPlex.isIsoSetoid 0 (Fin 1)) K0⟩
  have hcardK0 : K0.numNSimplices = 1 := by
    rw [NPlex.numNSimplices_def]
    have hns : K0.nSimplices = {{(0 : Fin 1)}} := by
      ext s
      rw [NPlex.mem_nSimplices_iff]
      constructor
      · rintro ⟨hs, _⟩
        rcases hs with ⟨v, rfl⟩
        fin_cases v
        simp
      · intro hs
        rw [Finset.mem_singleton] at hs
        subst hs
        exact ⟨K0.toComplex.singleton_mem 0, by simp⟩
    rw [hns, Finset.card_singleton]
  have hclass : ∀ C : Q, nPlexClassSimplices C = 1 := fun C ↦ by
    induction C using Quotient.inductionOn with
    | h K => rw [huniq_nplex K K0, nPlexClassSimplices_mk, hcardK0]
  have h0 : nPlexCountWithSimplices 1 0 0 = 0 := by
    rw [nPlexCountWithSimplices_def]
    have : IsEmpty {C : Q // nPlexClassSimplices C = 0} :=
      ⟨fun ⟨C, hC⟩ ↦ by have := hclass C; omega⟩
    exact Nat.card_of_isEmpty
  have h1 : nPlexCountWithSimplices 1 0 1 = 1 := by
    rw [nPlexCountWithSimplices_def]
    have : Unique {C : Q // nPlexClassSimplices C = 1} :=
      ⟨⟨⟨Quotient.mk (NPlex.isIsoSetoid 0 (Fin 1)) K0, hclass _⟩⟩,
        fun ⟨C, _⟩ ↦ Subtype.ext (Subsingleton.elim C _)⟩
    exact Nat.card_unique
  rw [nPlexCountingPoly_def]
  have hrange : Finset.range ((1 : ℕ).choose (0 + 1) + 1) = {0, 1} := by decide
  rw [hrange, Finset.sum_pair (by decide), h0, h1]
  simp

/-- Sharpness witness for `1 ≤ n`: at $n = 0$ and $p = 1$, $s_1^0(x) = x \neq 1 + x =
Z(S_1^{(1)}, 1 + x)$ on `Equiv.Perm (Fin 1)`. -/
theorem nPlexCountingPoly_one_zero_ne :
    nPlexCountingPoly 1 0 ≠
      MulAction.cycleIndexSubst (Equiv.Perm (Fin 1))
        (Set.powersetCard (Fin 1) (0 + 1)) (1 + Polynomial.X) := by
  rw [nPlexCountingPoly_one_zero, MulAction.cycleIndexSubst_def,
    show (0 + 1 : ℕ) = 1 from rfl, MulAction.cycleIndex_powersetCard_one,
    MulAction.cycleIndex_of_subsingleton, Fintype.card_fin, pow_one, MvPolynomial.eval₂_X]
  intro h
  have hcoeff := congrArg (fun P : Polynomial ℚ ↦ P.coeff 0) h
  simp only [Polynomial.coeff_X_zero] at hcoeff
  norm_num at hcoeff

/-- Sharpness witness for `1 ≤ n` on `symRGroup`: at $n = 0$ and $p = 1$,
$s_1^0(x) \neq Z(S_1^{(1)}, 1 + x)$. -/
theorem nPlexCountingPoly_one_zero_ne_symRGroup :
    nPlexCountingPoly 1 0 ≠
      MulAction.cycleIndexSubst (symRGroup 1 (0 + 1))
        (Set.powersetCard (Fin 1) (0 + 1)) (1 + Polynomial.X) := by
  rw [cycleIndexSubst_symRGroup_eq]
  exact nPlexCountingPoly_one_zero_ne

end MainTheorems

end Papers.arxiv_2601_04258
