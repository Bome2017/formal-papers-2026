module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Xie, "Derivative and multiplicity loci
   of elementary symmetric polynomials in positive characteristic", arXiv:2610.00259,
   https://arxiv.org/abs/2610.00259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.KrullDimension
public import TauCeti.RingTheory.MvPolynomial.OrderAt
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski

import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Definitions for Derivative and Multiplicity Loci of Elementary Symmetric Polynomials

This module formalizes the core definitions and basic API of Ying Xie,
*Derivative and multiplicity loci of elementary symmetric polynomials in positive characteristic*
(`arXiv:2610.00259`):

- Arithmetic parameters $L = n - d + 1$, $Q = p^{v_p(L)}$, $P_- = p^{\lceil \log_p d \rceil}$,
  and $P_+ = p^{\lfloor \log_p d \rfloor + 1}$ (§1.2).
- Squarefree higher partial derivatives $\partial_I$ for $I \subseteq [n]$, subset
  elementary symmetric polynomials $e_k(x_S)$, and the multilinear Taylor expansion of $e_d$.
- The order-$q$ derivative ideals and closed loci $C_q(e_d) = V(\partial_I e_d : |I| = q)$
  and the multiplicity-$s$ ideals and closed loci $Z_s(e_d) = V(\partial_I e_d : |I| < s)$
  (\eqref{eq:Cdef}--\eqref{eq:Zdef}), together with the order-of-vanishing characterization.
- Partition spaces associated to set partitions of $[n]$, single-large-block spaces,
  coordinate subspaces $V_S = V(x_j : j \notin S)$, coordinate function fields
  $F_S = K(x_i : i \in S)$, and affine Zariski dimension (§1.3).
- The translation stabilizer $\mathcal{T}(A) = \{v \in A^n : e_d(x + v) = e_d(x) \text{ in } A[x]\}$
  and gradient fiber ideals (§5).
-/

public section

namespace Papers.arxiv_2610_00259

open MvPolynomial

/-! ## Arithmetic Parameters $L$, $Q$, $P_-$, and $P_+$ -/

/-- The parameter $L = n - d + 1$ of Theorem 1.1 (`main.tex:132`). -/
def paramL (n d : ℕ) : ℕ := n - d + 1

theorem paramL_def (n d : ℕ) : paramL n d = n - d + 1 := by rfl

@[simp]
theorem paramL_pos (n d : ℕ) : 0 < paramL n d := Nat.succ_pos (n - d)

theorem paramL_ne_zero (n d : ℕ) : paramL n d ≠ 0 := (paramL_pos n d).ne'

theorem paramL_add_sub_one {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    paramL n d + (d - 1) = n := by
  dsimp [paramL]
  omega

/-- The parameter $Q = p^{v_p(L)} = p^{v_p(n - d + 1)}$ of Theorem 1.1 (`main.tex:132`). -/
def paramQ (p n d : ℕ) : ℕ := p ^ padicValNat p (paramL n d)

theorem paramQ_def (p n d : ℕ) : paramQ p n d = p ^ padicValNat p (paramL n d) := by rfl

@[simp]
theorem paramQ_pos {p : ℕ} (hp : 0 < p) (n d : ℕ) : 0 < paramQ p n d :=
  Nat.pow_pos hp

theorem paramQ_dvd_paramL (p n d : ℕ) : paramQ p n d ∣ paramL n d := by
  rw [paramQ_def, Nat.padicValNat_def]
  exact pow_multiplicity_dvd p (paramL n d)

theorem paramQ_mul_div_eq_paramL (p n d : ℕ) :
    paramQ p n d * (paramL n d / paramQ p n d) = paramL n d :=
  Nat.mul_div_cancel' (paramQ_dvd_paramL p n d)

theorem not_dvd_paramL_div_paramQ {p : ℕ} (hp : p.Prime) (n d : ℕ) :
    ¬ p ∣ (paramL n d / paramQ p n d) := by
  intro h
  have hmul : paramQ p n d * p ∣ paramL n d := by
    rw [← paramQ_mul_div_eq_paramL p n d]
    exact mul_dvd_mul_left _ h
  rw [paramQ_def, ← pow_succ, Nat.padicValNat_def,
    Nat.pow_dvd_iff_le_multiplicity hp.ne_one (paramL_ne_zero n d)] at hmul
  omega

/-- The smallest $p$-power at least $m$, $P_-(m) = p^{\lceil \log_p m \rceil}$
(`main.tex:149`). -/
def smallestPPowGe (p m : ℕ) : ℕ := p ^ Nat.clog p m

theorem smallestPPowGe_def (p m : ℕ) : smallestPPowGe p m = p ^ Nat.clog p m := by rfl

theorem le_smallestPPowGe {p : ℕ} (hp : 1 < p) (m : ℕ) : m ≤ smallestPPowGe p m :=
  Nat.le_pow_clog hp m

theorem smallestPPowGe_le_pow_iff {p m k : ℕ} (hp : 1 < p) :
    smallestPPowGe p m ≤ p ^ k ↔ m ≤ p ^ k := by
  rw [smallestPPowGe_def, Nat.pow_le_pow_iff_right hp, Nat.clog_le_iff_le_pow hp]

/-- The smallest $p$-power strictly greater than $m$, $P_+(m) = p^{\lfloor \log_p m \rfloor + 1}$
(`main.tex:149, 362`). -/
def smallestPPowGt (p m : ℕ) : ℕ := p ^ (Nat.log p m + 1)

theorem smallestPPowGt_def (p m : ℕ) : smallestPPowGt p m = p ^ (Nat.log p m + 1) := by rfl

theorem lt_smallestPPowGt {p : ℕ} (hp : 1 < p) (m : ℕ) : m < smallestPPowGt p m :=
  Nat.lt_pow_succ_log_self hp m

theorem smallestPPowGt_le_pow_iff {p m k : ℕ} (hp : 1 < p) (hm : 0 < m) :
    smallestPPowGt p m ≤ p ^ k ↔ m < p ^ k := by
  rw [smallestPPowGt_def, Nat.pow_le_pow_iff_right hp, Nat.succ_le_iff, ← not_le,
    Nat.le_log_iff_pow_le hp hm.ne', not_le]

theorem smallestPPowGe_succ {p : ℕ} (hp : 1 < p) {m : ℕ} (hm : 0 < m) :
    smallestPPowGe p (m + 1) = smallestPPowGt p m := by
  apply le_antisymm
  · rw [smallestPPowGt_def, smallestPPowGe_le_pow_iff hp, ← smallestPPowGt_def]
    exact lt_smallestPPowGt hp m
  · rw [smallestPPowGe_def, smallestPPowGt_le_pow_iff hp hm, ← smallestPPowGe_def]
    exact le_smallestPPowGe hp (m + 1)

theorem smallestPPowGt_dvd_paramL_iff {p : ℕ} (hp : p.Prime) (n d : ℕ) {m : ℕ} (hm : 0 < m) :
    smallestPPowGt p m ∣ paramL n d ↔ m < paramQ p n d := by
  rw [smallestPPowGt_def, Nat.pow_dvd_iff_le_multiplicity hp.ne_one (paramL_ne_zero n d),
    ← Nat.padicValNat_def, ← Nat.pow_le_pow_iff_right hp.one_lt,
    ← smallestPPowGt_def, smallestPPowGt_le_pow_iff hp.one_lt hm, ← paramQ_def]

theorem smallestPPowGe_dvd_paramL_iff {p : ℕ} (hp : p.Prime) (n d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    smallestPPowGe p m ∣ paramL n d ↔ m ≤ paramQ p n d := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [smallestPPowGe_succ hp.one_lt (by omega), smallestPPowGt_dvd_paramL_iff hp n d (by omega),
    Nat.succ_le_iff]

/-! ## Squarefree Higher Partial Derivatives $\partial_I$ and Subset $e_k(x_S)$ -/

/-- The squarefree partial derivative operator $\partial_I = \prod_{i \in I} \partial_i$
differentiating once in each variable indexed by $I$ (`main.tex:110-112`). -/
noncomputable def pderivFinset {σ R : Type*} [CommSemiring R] (I : Finset σ) :
    Module.End R (MvPolynomial σ R) :=
  I.noncommProd (fun i => (MvPolynomial.pderiv (R := R) i).toLinearMap) (by
    intro i _ j _ _
    exact LinearMap.ext fun f => MvPolynomial.pderiv_comm i j f)

theorem pderivFinset_def {σ R : Type*} [CommSemiring R] (I : Finset σ) :
    pderivFinset (R := R) I =
      I.noncommProd (fun i => (MvPolynomial.pderiv (R := R) i).toLinearMap) (by
        intro i _ j _ _
        exact LinearMap.ext fun f => MvPolynomial.pderiv_comm i j f) := by rfl

@[simp]
theorem pderivFinset_empty {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    pderivFinset (∅ : Finset σ) f = f := by
  rw [pderivFinset_def, Finset.noncommProd_empty]
  rfl

@[simp]
theorem pderivFinset_insert {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {i : σ} {I : Finset σ} (hi : i ∉ I) (f : MvPolynomial σ R) :
    pderivFinset (insert i I) f = MvPolynomial.pderiv i (pderivFinset I f) := by
  rw [pderivFinset_def, Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
  rfl

@[simp]
theorem pderivFinset_singleton {σ R : Type*} [CommSemiring R]
    (i : σ) (f : MvPolynomial σ R) :
    pderivFinset ({i} : Finset σ) f = MvPolynomial.pderiv i f := by
  classical
  rw [pderivFinset_def, Finset.noncommProd_singleton]
  rfl

theorem pderiv_pderivFinset_comm {σ R : Type*} [CommSemiring R]
    (i : σ) (I : Finset σ) (f : MvPolynomial σ R) :
    MvPolynomial.pderiv i (pderivFinset I f) = pderivFinset I (MvPolynomial.pderiv i f) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [pderivFinset_insert hj, pderivFinset_insert hj, MvPolynomial.pderiv_comm i j, ih]

theorem pderivFinset_union_of_disjoint {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {I J : Finset σ} (hIJ : Disjoint I J) (f : MvPolynomial σ R) :
    pderivFinset (I ∪ J) f = pderivFinset I (pderivFinset J f) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haJ : a ∉ J := Finset.disjoint_left.mp hIJ (Finset.mem_insert_self a s)
    have hsJ : Disjoint s J := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hIJ
    rw [Finset.insert_union, pderivFinset_insert (by simp [ha, haJ]),
      pderivFinset_insert ha, ih hsJ]

theorem pderivFinset_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (I : Finset σ) (f : MvPolynomial σ R) :
    pderivFinset I (MvPolynomial.map φ f) = MvPolynomial.map φ (pderivFinset I f) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [pderivFinset_insert ha, pderivFinset_insert ha, ih, MvPolynomial.pderiv_map]

/-- The degree-$k$ elementary symmetric polynomial in the subset of variables indexed by $S$:
$e_k(x_S) = \sum_{J \subseteq S, |J| = k} \prod_{i \in J} x_i$ (`main.tex:105-110`). -/
noncomputable def esymmSubset {σ : Type*} (R : Type*) [CommSemiring R]
    (S : Finset σ) (k : ℕ) : MvPolynomial σ R :=
  ∑ J ∈ S.powersetCard k, ∏ i ∈ J, MvPolynomial.X i

theorem esymmSubset_def {σ : Type*} (R : Type*) [CommSemiring R]
    (S : Finset σ) (k : ℕ) :
    esymmSubset R S k = ∑ J ∈ S.powersetCard k, ∏ i ∈ J, MvPolynomial.X i := by rfl

theorem esymmSubset_eq_multiset_esymm {σ : Type*} (R : Type*) [CommSemiring R]
    (S : Finset σ) (k : ℕ) :
    esymmSubset R S k = (S.val.map MvPolynomial.X).esymm k := by
  rw [esymmSubset_def, Finset.esymm_map_val]

@[simp]
theorem esymmSubset_univ {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R] (k : ℕ) :
    esymmSubset R (Finset.univ : Finset σ) k = MvPolynomial.esymm σ R k := by
  rw [esymmSubset_eq_multiset_esymm, MvPolynomial.esymm_eq_multiset_esymm]

@[simp]
theorem esymmSubset_zero {σ : Type*} (R : Type*) [CommSemiring R] (S : Finset σ) :
    esymmSubset R S 0 = 1 := by
  simp [esymmSubset_def]

theorem esymmSubset_eq_zero_of_card_lt {σ : Type*} (R : Type*) [CommSemiring R]
    {S : Finset σ} {k : ℕ} (hk : S.card < k) :
    esymmSubset R S k = 0 := by
  rw [esymmSubset_eq_multiset_esymm]
  exact Multiset.esymm_of_card_lt (by simpa using hk)

theorem esymmSubset_card {σ : Type*} (R : Type*) [CommSemiring R] (S : Finset σ) :
    esymmSubset R S S.card = ∏ i ∈ S, MvPolynomial.X i := by
  simp [esymmSubset_def]

theorem esymmSubset_insert {σ : Type*} [DecidableEq σ] (R : Type*) [CommSemiring R]
    {i : σ} {S : Finset σ} (hi : i ∉ S) (k : ℕ) :
    esymmSubset R (insert i S) (k + 1) =
      esymmSubset R S (k + 1) + MvPolynomial.X i * esymmSubset R S k := by
  rw [esymmSubset_eq_multiset_esymm, esymmSubset_eq_multiset_esymm,
    esymmSubset_eq_multiset_esymm, Finset.insert_val_of_notMem hi, Multiset.map_cons,
    Multiset.esymm_cons]

theorem esymmSubset_map {σ : Type*} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (T : Finset σ) (k : ℕ) :
    MvPolynomial.map φ (esymmSubset R T k) = esymmSubset S T k := by
  simp [esymmSubset_def, map_sum, map_prod]

theorem aeval_esymmSubset {σ : Type*} {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (S : Finset σ) (k : ℕ) (v : σ → A) :
    MvPolynomial.aeval v (esymmSubset R S k) = (S.val.map v).esymm k := by
  rw [esymmSubset_def, map_sum, Finset.esymm_map_val]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp [map_prod]

theorem eval_esymmSubset {σ : Type*} {R : Type*} [CommSemiring R]
    (S : Finset σ) (k : ℕ) (v : σ → R) :
    MvPolynomial.eval v (esymmSubset R S k) = (S.val.map v).esymm k := by
  simpa using aeval_esymmSubset (R := R) (A := R) S k v

theorem pderiv_esymmSubset_of_notMem {σ : Type*} {R : Type*} [CommSemiring R]
    {i : σ} {S : Finset σ} (hi : i ∉ S) (k : ℕ) :
    MvPolynomial.pderiv i (esymmSubset R S k) = 0 := by
  classical
  rw [esymmSubset_def, map_sum]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hiJ : i ∉ J := fun h => hi ((Finset.mem_powersetCard.mp hJ).1 h)
  clear hJ hi S k
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hia : i ≠ a := fun h => hiJ (h ▸ Finset.mem_insert_self a t)
    have hit : i ∉ t := fun h => hiJ (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert ha, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne hia.symm, ih hit]
    simp

theorem pderiv_esymmSubset_of_mem {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    {i : σ} {S : Finset σ} (hi : i ∈ S) (k : ℕ) :
    MvPolynomial.pderiv i (esymmSubset R S (k + 1)) = esymmSubset R (S.erase i) k := by
  have hS : insert i (S.erase i) = S := Finset.insert_erase hi
  have hni : i ∉ S.erase i := Finset.notMem_erase i S
  conv_lhs => rw [← hS, esymmSubset_insert R hni k]
  rw [map_add, pderiv_esymmSubset_of_notMem hni, zero_add, Derivation.leibniz,
    MvPolynomial.pderiv_X_self, pderiv_esymmSubset_of_notMem hni]
  simp

theorem pderivFinset_esymmSubset {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    (I S : Finset σ) (d : ℕ) :
    pderivFinset I (esymmSubset R S d) =
      if I ⊆ S ∧ I.card ≤ d then esymmSubset R (S \ I) (d - I.card) else 0 := by
  induction I using Finset.induction_on generalizing d with
  | empty => simp
  | @insert a I ha ih =>
    rw [pderivFinset_insert ha, ih]
    by_cases hI : I ⊆ S ∧ I.card ≤ d
    · simp only [hI, and_self, ↓reduceIte]
      by_cases haS : a ∈ S
      · have haSI : a ∈ S \ I := Finset.mem_sdiff.mpr ⟨haS, ha⟩
        have hsub : insert a I ⊆ S := Finset.insert_subset_iff.mpr ⟨haS, hI.1⟩
        by_cases hle : (insert a I).card ≤ d
        · simp only [hsub, hle, and_self, ↓reduceIte]
          have hcard : (insert a I).card = I.card + 1 := Finset.card_insert_of_notMem ha
          have hpos : d - I.card = (d - (insert a I).card) + 1 := by omega
          rw [hpos, pderiv_esymmSubset_of_mem haSI, Finset.sdiff_insert]
        · have hne : ¬ (insert a I ⊆ S ∧ (insert a I).card ≤ d) := fun h => hle h.2
          simp only [hne, ↓reduceIte]
          have hcard : (insert a I).card = I.card + 1 := Finset.card_insert_of_notMem ha
          have hzero : d - I.card = 0 := by omega
          rw [hzero, esymmSubset_zero, Derivation.map_one_eq_zero]
      · have haSI : a ∉ S \ I := fun h => haS (Finset.mem_sdiff.mp h).1
        have hne : ¬ (insert a I ⊆ S ∧ (insert a I).card ≤ d) := fun h =>
          haS (h.1 (Finset.mem_insert_self a I))
        simp only [hne, ↓reduceIte]
        exact pderiv_esymmSubset_of_notMem haSI _
    · have hne : ¬ (insert a I ⊆ S ∧ (insert a I).card ≤ d) := fun h =>
        hI ⟨(Finset.subset_insert a I).trans h.1,
          (Finset.card_le_card (Finset.subset_insert a I)).trans h.2⟩
      simp only [hI, hne, ↓reduceIte, map_zero]

theorem pderivFinset_esymm {σ : Type*} [Fintype σ] [DecidableEq σ]
    {R : Type*} [CommSemiring R] (I : Finset σ) (d : ℕ) :
    pderivFinset I (MvPolynomial.esymm σ R d) =
      if I.card ≤ d then esymmSubset R Iᶜ (d - I.card) else 0 := by
  rw [← esymmSubset_univ, pderivFinset_esymmSubset]
  have hsub : I ⊆ (Finset.univ : Finset σ) := Finset.subset_univ I
  simp [hsub, Finset.compl_eq_univ_sdiff]

theorem pderivFinset_esymm_of_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    {R : Type*} [CommSemiring R] {I : Finset σ} {d : ℕ} (hI : I.card ≤ d) :
    pderivFinset I (MvPolynomial.esymm σ R d) = esymmSubset R Iᶜ (d - I.card) := by
  simp [pderivFinset_esymm, hI]

theorem pderivFinset_esymm_of_gt {σ : Type*} [Fintype σ]
    {R : Type*} [CommSemiring R] {I : Finset σ} {d : ℕ} (hI : d < I.card) :
    pderivFinset I (MvPolynomial.esymm σ R d) = 0 := by
  classical
  simp [pderivFinset_esymm, not_le.mpr hI]

theorem pderiv_pderivFinset_esymm_of_mem {σ : Type*} [Fintype σ]
    {R : Type*} [CommSemiring R] {i : σ} {I : Finset σ} (hi : i ∈ I) (d : ℕ) :
    MvPolynomial.pderiv i (pderivFinset I (MvPolynomial.esymm σ R d)) = 0 := by
  classical
  rw [pderivFinset_esymm]
  split_ifs
  · exact pderiv_esymmSubset_of_notMem (by simpa using hi) _
  · exact map_zero _

/-- Difference identity (`eq:difference`, `main.tex:454`): for distinct $i, j \notin T$ and
$|T| + 2 \le d$, $\partial_{T \cup \{i\}} e_d - \partial_{T \cup \{j\}} e_d =
(x_j - x_i) \partial_{T \cup \{i, j\}} e_d$. -/
theorem pderivFinset_insert_sub_pderivFinset_insert {σ : Type*} [Fintype σ] [DecidableEq σ]
    {R : Type*} [CommRing R] {T : Finset σ} {i j : σ} (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j)
    {d : ℕ} (hd : T.card + 2 ≤ d) :
    pderivFinset (insert i T) (MvPolynomial.esymm σ R d) -
      pderivFinset (insert j T) (MvPolynomial.esymm σ R d) =
      (MvPolynomial.X j - MvPolynomial.X i) *
        pderivFinset (insert i (insert j T)) (MvPolynomial.esymm σ R d) := by
  have hc1 : (insert i T).card ≤ d := by
    rw [Finset.card_insert_of_notMem hi]; omega
  have hc2 : (insert j T).card ≤ d := by
    rw [Finset.card_insert_of_notMem hj]; omega
  have hiJ : i ∉ insert j T := by simp [hij, hi]
  have hc12 : (insert i (insert j T)).card ≤ d := by
    rw [Finset.card_insert_of_notMem hiJ, Finset.card_insert_of_notMem hj]; omega
  rw [pderivFinset_esymm_of_le hc1, pderivFinset_esymm_of_le hc2,
    pderivFinset_esymm_of_le hc12]
  have hsub1 : d - (insert i T).card = (d - (insert i (insert j T)).card) + 1 := by
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiJ,
      Finset.card_insert_of_notMem hj]; omega
  have hsub2 : d - (insert j T).card = (d - (insert i (insert j T)).card) + 1 := by
    rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hiJ,
      Finset.card_insert_of_notMem hj]; omega
  have hcompl1 : (insert i T)ᶜ = insert j (insert i (insert j T))ᶜ := by
    ext k
    simp only [Finset.mem_compl, Finset.mem_insert]
    by_cases hkj : k = j
    · subst hkj; simp [hij.symm, hj]
    · tauto
  have hcompl2 : (insert j T)ᶜ = insert i (insert i (insert j T))ᶜ := by
    ext k
    simp only [Finset.mem_compl, Finset.mem_insert]
    by_cases hki : k = i
    · subst hki; simp [hij, hi]
    · tauto
  have hjnot : j ∉ (insert i (insert j T))ᶜ := by simp
  have hinot : i ∉ (insert i (insert j T))ᶜ := by simp
  rw [hsub1, hsub2, hcompl1, hcompl2, esymmSubset_insert R hjnot, esymmSubset_insert R hinot]
  ring

/-! ## Multilinear Taylor Expansion of $e_d$ -/

private theorem prod_X_eq_monomial_sum_single {σ R : Type*} [CommSemiring R] (I : Finset σ) :
    (∏ i ∈ I, (MvPolynomial.X i : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ I, Finsupp.single i 1) 1 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem sum_single_apply {σ : Type*} [DecidableEq σ] (I : Finset σ) (i : σ) :
    (∑ a ∈ I, Finsupp.single a (1 : ℕ)) i = if i ∈ I then 1 else 0 := by
  simp [Finset.sum_apply', Finsupp.single_apply]

private theorem support_sum_single {σ : Type*} (I : Finset σ) :
    (∑ a ∈ I, Finsupp.single a (1 : ℕ)).support = I := by
  classical
  ext i
  simp [sum_single_apply]

private theorem sum_single_eq_self_of_le_one {σ : Type*} (v : σ →₀ ℕ)
    (hv : ∀ i, v i ≤ 1) :
    ∑ a ∈ v.support, Finsupp.single a 1 = v := by
  classical
  ext i
  rw [sum_single_apply]
  by_cases hi : i ∈ v.support
  · have hpos : 0 < v i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle := hv i
    simp [hi]; omega
  · simp [hi, Finsupp.notMem_support_iff.mp hi]

/-- Multilinear Taylor expansion of $e_d$:
$e_d(x + v) = \sum_{I \subseteq [n]} (\partial_I e_d)(v) \prod_{i \in I} x_i$,
valid over every commutative ring regardless of characteristic (`main.tex:571-574`). -/
theorem taylor_esymm_eq_sum {σ R : Type*} [Fintype σ] [CommRing R] (v : σ → R) (d : ℕ) :
    MvPolynomial.taylor v (MvPolynomial.esymm σ R d) =
      ∑ I : Finset σ,
        MvPolynomial.C (MvPolynomial.eval v (pderivFinset I (MvPolynomial.esymm σ R d))) *
          ∏ i ∈ I, MvPolynomial.X i := by
  classical
  have hlhs : MvPolynomial.taylor v (MvPolynomial.esymm σ R d) =
      ∑ J ∈ (Finset.univ : Finset σ).powersetCard d,
        ∏ j ∈ J, (MvPolynomial.X j + MvPolynomial.C (v j)) := by
    rw [← esymmSubset_univ, esymmSubset_def, MvPolynomial.taylor_apply, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [map_prod]
  rw [hlhs]
  have hexpand : ∀ J : Finset σ,
      ∏ j ∈ J, (MvPolynomial.X j + MvPolynomial.C (v j)) =
        ∑ I ∈ J.powerset,
          MvPolynomial.C (∏ k ∈ J \ I, v k) * ∏ i ∈ I, MvPolynomial.X i := by
    intro J
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_comm, map_prod]
  simp_rw [hexpand]
  rw [Finset.sum_sigma']
  have hrhs : ∑ I : Finset σ,
      MvPolynomial.C (MvPolynomial.eval v (pderivFinset I (MvPolynomial.esymm σ R d))) *
        ∏ i ∈ I, MvPolynomial.X i =
      ∑ I ∈ (Finset.univ : Finset (Finset σ)).filter (fun I => I.card ≤ d),
        ∑ K ∈ Iᶜ.powersetCard (d - I.card),
          MvPolynomial.C (∏ k ∈ K, v k) * ∏ i ∈ I, MvPolynomial.X i := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset σ))
      (fun I => I.card ≤ d)]
    have hzero : ∑ I ∈ (Finset.univ : Finset (Finset σ)).filter (fun I => ¬ I.card ≤ d),
        MvPolynomial.C (MvPolynomial.eval v (pderivFinset I (MvPolynomial.esymm σ R d))) *
          ∏ i ∈ I, MvPolynomial.X i = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      have hgt : d < I.card := Nat.lt_of_not_ge (Finset.mem_filter.mp hI).2
      rw [pderivFinset_esymm_of_gt hgt, map_zero, map_zero, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hle : I.card ≤ d := (Finset.mem_filter.mp hI).2
    rw [pderivFinset_esymm_of_le hle, esymmSubset_def, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp [map_prod]
  rw [hrhs, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => ⟨p.2, p.1 \ p.2⟩)
    (fun q => ⟨q.1 ∪ q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J, I⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨_, hJ⟩, hIJ⟩
    refine ⟨(Finset.card_le_card hIJ).trans_eq hJ, ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_sdiff] at hk
      exact Finset.mem_compl.mpr hk.2
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIJ, hJ]
  · rintro ⟨I, K⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.mem_powerset] at hq ⊢
    rcases hq with ⟨hId, hKIc, hKc⟩
    have hdisj : Disjoint I K :=
      Finset.disjoint_right.mpr fun k hk => Finset.mem_compl.mp (hKIc hk)
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hKc]
    omega
  · rintro ⟨J, I⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    exact Sigma.ext (Finset.union_sdiff_of_subset hp.2) (heq_of_eq rfl)
  · rintro ⟨I, K⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    have hdisj : Disjoint I K :=
      Finset.disjoint_right.mpr fun k hk => Finset.mem_compl.mp (hq.2.1 hk)
    exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
  · rintro ⟨J, I⟩ _
    rfl

/-- Exact monomial coefficients of the Taylor expansion $e_d(x + v)$ over any commutative ring. -/
theorem coeff_taylor_esymm {σ R : Type*} [Fintype σ] [CommRing R] (v : σ → R) (d : ℕ)
    (u : σ →₀ ℕ) :
    (MvPolynomial.taylor v (MvPolynomial.esymm σ R d)).coeff u =
      if ∀ i, u i ≤ 1 then
        MvPolynomial.eval v (pderivFinset u.support (MvPolynomial.esymm σ R d))
      else 0 := by
  classical
  rw [taylor_esymm_eq_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ I : Finset σ,
      (MvPolynomial.C (MvPolynomial.eval v (pderivFinset I (MvPolynomial.esymm σ R d))) *
        ∏ i ∈ I, MvPolynomial.X i).coeff u =
        if ∑ i ∈ I, Finsupp.single i 1 = u then
          MvPolynomial.eval v (pderivFinset I (MvPolynomial.esymm σ R d))
        else 0 := by
    intro I
    rw [prod_X_eq_monomial_sum_single, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hu : ∀ i, u i ≤ 1
  · simp only [hu]
    rw [Finset.sum_eq_single u.support]
    · simp [sum_single_eq_self_of_le_one u hu]
    · intro I _ hIne
      rw [ite_eq_right_iff]
      intro hEq
      exfalso
      apply hIne
      rw [← hEq, support_sum_single]
    · intro h
      exact absurd (Finset.mem_univ u.support) h
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [ite_eq_right_iff]
    intro hEq
    exfalso
    apply hu
    intro i
    rw [← hEq, sum_single_apply]
    split_ifs <;> omega

/-! ## Derivative and Multiplicity Ideals and Loci $C_q(e_d)$ and $Z_s(e_d)$ -/

/-- The defining ideal of the order-$q$ derivative locus $C_q(e_d) = V(\partial_I e_d : |I| = q)$
(`eq:Cdef`, `main.tex:117`). -/
noncomputable def derivIdeal (K : Type*) [CommRing K] (n d q : ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span { f | ∃ I : Finset (Fin n), I.card = q ∧
    f = pderivFinset I (MvPolynomial.esymm (Fin n) K d) }

theorem derivIdeal_def (K : Type*) [CommRing K] (n d q : ℕ) :
    derivIdeal K n d q =
      Ideal.span { f | ∃ I : Finset (Fin n), I.card = q ∧
        f = pderivFinset I (MvPolynomial.esymm (Fin n) K d) } := by rfl

/-- The defining ideal of the multiplicity-$s$ locus $Z_s(e_d) = V(\partial_I e_d : |I| < s)$
(`eq:Zdef`, `main.tex:119`). -/
noncomputable def multIdeal (K : Type*) [CommRing K] (n d s : ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span { f | ∃ I : Finset (Fin n), I.card < s ∧
    f = pderivFinset I (MvPolynomial.esymm (Fin n) K d) }

theorem multIdeal_def (K : Type*) [CommRing K] (n d s : ℕ) :
    multIdeal K n d s =
      Ideal.span { f | ∃ I : Finset (Fin n), I.card < s ∧
        f = pderivFinset I (MvPolynomial.esymm (Fin n) K d) } := by rfl

theorem derivIdeal_le_multIdeal (K : Type*) [CommRing K] (n d q : ℕ) :
    derivIdeal K n d q ≤ multIdeal K n d (q + 1) := by
  rw [derivIdeal_def, multIdeal_def]
  apply Ideal.span_mono
  rintro f ⟨I, hI, rfl⟩
  exact ⟨I, by omega, rfl⟩

/-- The underlying closed set of the order-$q$ derivative locus $C_q(e_d)$ in $\mathbb{A}^n_K$
(`eq:Cdef`, `main.tex:117`). -/
noncomputable def derivLocus (K : Type*) [Field K] (n d q : ℕ) : Set (Fin n → K) :=
  MvPolynomial.zeroLocus K (derivIdeal K n d q)

theorem derivLocus_def (K : Type*) [Field K] (n d q : ℕ) :
    derivLocus K n d q = MvPolynomial.zeroLocus K (derivIdeal K n d q) := by rfl

/-- The underlying closed set of the multiplicity-$s$ locus $Z_s(e_d)$ in $\mathbb{A}^n_K$
(`eq:Zdef`, `main.tex:119`). -/
noncomputable def multLocus (K : Type*) [Field K] (n d s : ℕ) : Set (Fin n → K) :=
  MvPolynomial.zeroLocus K (multIdeal K n d s)

theorem multLocus_def (K : Type*) [Field K] (n d s : ℕ) :
    multLocus K n d s = MvPolynomial.zeroLocus K (multIdeal K n d s) := by rfl

theorem mem_derivLocus_iff {K : Type*} [Field K] {n d q : ℕ} {x : Fin n → K} :
    x ∈ derivLocus K n d q ↔
      ∀ I : Finset (Fin n), I.card = q →
        MvPolynomial.eval x (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) = 0 := by
  rw [derivLocus_def, derivIdeal_def, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, MvPolynomial.aeval_eq_eval]
  exact ⟨fun h I hI => h _ ⟨I, hI, rfl⟩, by rintro h _ ⟨I, hI, rfl⟩; exact h I hI⟩

theorem mem_multLocus_iff {K : Type*} [Field K] {n d s : ℕ} {x : Fin n → K} :
    x ∈ multLocus K n d s ↔
      ∀ I : Finset (Fin n), I.card < s →
        MvPolynomial.eval x (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) = 0 := by
  rw [multLocus_def, multIdeal_def, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, MvPolynomial.aeval_eq_eval]
  exact ⟨fun h I hI => h _ ⟨I, hI, rfl⟩, by rintro h _ ⟨I, hI, rfl⟩; exact h I hI⟩

theorem multLocus_subset_derivLocus (K : Type*) [Field K] (n d q : ℕ) :
    multLocus K n d (q + 1) ⊆ derivLocus K n d q := fun _ hx =>
  mem_derivLocus_iff.mpr fun I hI => mem_multLocus_iff.mp hx I (by omega)

theorem isClosed_derivLocus {K : Type*} [Field K] (n d q : ℕ) :
    @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n))
      (derivLocus K n d q) := by
  rw [derivLocus_def]
  exact (AlgebraicGeometry.isClosed_affineZariski_iff (K := K) (σ := Fin n)).mpr
    ⟨derivIdeal K n d q, rfl⟩

theorem isClosed_multLocus {K : Type*} [Field K] (n d s : ℕ) :
    @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n))
      (multLocus K n d s) := by
  rw [multLocus_def]
  exact (AlgebraicGeometry.isClosed_affineZariski_iff (K := K) (σ := Fin n)).mpr
    ⟨multIdeal K n d s, rfl⟩

/-- The underlying set of $Z_s(e_d)$ consists precisely of the points at which $e_d$ has order of
vanishing at least $s$, in every characteristic (`main.tex:123-125`). -/
theorem mem_multLocus_iff_le_orderAt {K : Type*} [Field K] {n d s : ℕ} {x : Fin n → K} :
    x ∈ multLocus K n d s ↔
      (s : ℕ∞) ≤ (MvPolynomial.esymm (Fin n) K d).orderAt x := by
  rw [MvPolynomial.le_orderAt_iff, mem_multLocus_iff]
  have hdeg_sum : ∀ I : Finset (Fin n),
      (∑ i ∈ I, Finsupp.single i (1 : ℕ)).degree = I.card := by
    intro I
    rw [map_sum]
    simp [Finsupp.degree_single]
  constructor
  · intro h u hu
    rw [coeff_taylor_esymm]
    split_ifs with hle
    · have hdeg : u.degree = u.support.card := by
        conv_lhs => rw [← sum_single_eq_self_of_le_one u hle]
        exact hdeg_sum u.support
      have hcard : u.support.card < s := by
        have : (u.degree : ℕ∞) < (s : ℕ∞) := hu
        rw [Nat.cast_lt, hdeg] at this
        exact this
      exact h u.support hcard
    · rfl
  · intro h I hI
    let u : Fin n →₀ ℕ := ∑ i ∈ I, Finsupp.single i 1
    have hu1 : ∀ i, u i ≤ 1 := fun i => by
      simp only [u, sum_single_apply]
      split_ifs <;> omega
    have hsupp : u.support = I := support_sum_single I
    have hdeg : u.degree = I.card := hdeg_sum I
    have hlt : (u.degree : ℕ∞) < (s : ℕ∞) := by
      rw [hdeg, Nat.cast_lt]
      exact hI
    have h0 := h u hlt
    rw [coeff_taylor_esymm] at h0
    simpa [hu1, hsupp] using h0

/-! ## Partition Spaces, Coordinate Subspaces, and Affine Zariski Dimension -/

/-- The affine Zariski topological Krull dimension of a subset $Z \subseteq \mathbb{A}^n_K$
(`main.tex:125`). -/
noncomputable abbrev affineDim {K : Type*} [Field K] {n : ℕ} (Z : Set (Fin n → K)) :
    WithBot ℕ∞ :=
  @topologicalKrullDim {x // x ∈ Z}
    (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K (Fin n)))

/-- The partition space $D_\pi \subseteq \mathbb{A}^n_K$ on which coordinates agree within each
block of the set partition $\pi$ of $[n]$ (`main.tex:170-171`). -/
def partitionSpace (K : Type*) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) : Set (Fin n → K) :=
  { x | ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j }

theorem partitionSpace_def (K : Type*) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionSpace K π = { x | ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j } := by rfl

theorem mem_partitionSpace_iff {K : Type*} {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} {x : Fin n → K} :
    x ∈ partitionSpace K π ↔ ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j := by rfl

/-- The partition space $D_\pi$ as a $K$-linear subspace of $K^n$. -/
def partitionSubmodule (K : Type*) [Semiring K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) : Submodule K (Fin n → K) where
  carrier := partitionSpace K π
  add_mem' hx hy B hB i hi j hj := by simp [hx B hB i hi j hj, hy B hB i hi j hj]
  zero_mem' B _ i _ j _ := rfl
  smul_mem' c x hx B hB i hi j hj := by simp [hx B hB i hi j hj]

@[simp]
theorem coe_partitionSubmodule (K : Type*) [Semiring K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (partitionSubmodule K π : Set (Fin n → K)) = partitionSpace K π := by rfl

/-- The defining linear ideal $P_\pi = (x_i - x_j : i, j \text{ in the same block of } \pi)$
of the partition space $D_\pi$. -/
noncomputable def partitionIdeal (K : Type*) [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span { f | ∃ B ∈ π.parts, ∃ i ∈ B, ∃ j ∈ B,
    f = MvPolynomial.X i - MvPolynomial.X j }

theorem partitionIdeal_def (K : Type*) [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionIdeal K π = Ideal.span { f | ∃ B ∈ π.parts, ∃ i ∈ B, ∃ j ∈ B,
      f = MvPolynomial.X i - MvPolynomial.X j } := by rfl

theorem zeroLocus_partitionIdeal (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    MvPolynomial.zeroLocus K (partitionIdeal K π) = partitionSpace K π := by
  ext x
  rw [partitionIdeal_def, MvPolynomial.zeroLocus_span, mem_partitionSpace_iff]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h B hB i hi j hj => sub_eq_zero.mp (by simpa using h _ ⟨B, hB, i, hi, j, hj, rfl⟩),
    by rintro h _ ⟨B, hB, i, hi, j, hj, rfl⟩; simp [h B hB i hi j hj]⟩

/-- The partition space on which all coordinates outside $S$ are equal (`main.tex:184-188`). -/
def singleLargeBlockSpace (K : Type*) {n : ℕ} (S : Finset (Fin n)) : Set (Fin n → K) :=
  { x | ∀ i ∉ S, ∀ j ∉ S, x i = x j }

theorem singleLargeBlockSpace_def (K : Type*) {n : ℕ} (S : Finset (Fin n)) :
    singleLargeBlockSpace K S = { x | ∀ i ∉ S, ∀ j ∉ S, x i = x j } := by rfl

theorem mem_singleLargeBlockSpace_iff {K : Type*} {n : ℕ} {S : Finset (Fin n)} {x : Fin n → K} :
    x ∈ singleLargeBlockSpace K S ↔ ∀ i ∉ S, ∀ j ∉ S, x i = x j := by rfl

/-- The set partition of $[n]$ into singletons $\{i\}$ for $i \in S$ and one complementary
block $S^c$ (valid whenever $S \ne \mathrm{univ}$). -/
def singleLargeBlockPartition {n : ℕ} (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := insert Sᶜ (S.image fun i => ({i} : Finset (Fin n)))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hA hB
    change Disjoint A B
    rcases hA with rfl | ⟨i, hi, rfl⟩ <;> rcases hB with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hAB
    · rw [Finset.disjoint_singleton_right]; simpa using hj
    · rw [Finset.disjoint_singleton_left]; simpa using hi
    · rw [Finset.disjoint_singleton]
      intro hij; exact hAB (by rw [hij])
  sup_parts := by
    ext k
    simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, iff_true,
      id_eq]
    by_cases hk : k ∈ S
    · exact ⟨{k}, Or.inr ⟨k, hk, rfl⟩, Finset.mem_singleton_self k⟩
    · exact ⟨Sᶜ, Or.inl rfl, Finset.mem_compl.mpr hk⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or, not_exists,
      not_and]
    refine ⟨?_, fun i _ h => Finset.singleton_ne_empty i h⟩
    intro h
    apply hS
    ext k
    simp only [Finset.mem_univ, iff_true]
    by_contra hk
    have hk' : k ∈ Sᶜ := Finset.mem_compl.mpr hk
    rw [← h] at hk'
    exact Finset.notMem_empty k hk'

theorem partitionSpace_singleLargeBlockPartition (K : Type*) {n : ℕ}
    (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    partitionSpace K (singleLargeBlockPartition S hS) = singleLargeBlockSpace K S := by
  ext x
  simp only [mem_partitionSpace_iff, mem_singleLargeBlockSpace_iff, singleLargeBlockPartition,
    Finset.mem_insert, Finset.mem_image]
  constructor
  · intro h i hi j hj
    exact h Sᶜ (Or.inl rfl) i (Finset.mem_compl.mpr hi) j (Finset.mem_compl.mpr hj)
  · intro h B hB i hi j hj
    rcases hB with rfl | ⟨k, _, rfl⟩
    · exact h i (Finset.mem_compl.mp hi) j (Finset.mem_compl.mp hj)
    · rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]

theorem card_parts_singleLargeBlockPartition {n : ℕ}
    (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    (singleLargeBlockPartition S hS).parts.card = S.card + 1 := by
  have hne : Sᶜ ∉ S.image (fun i => ({i} : Finset (Fin n))) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i hi heq
    have hmem : i ∈ Sᶜ := heq ▸ Finset.mem_singleton_self i
    exact (Finset.mem_compl.mp hmem) hi
  simp only [singleLargeBlockPartition, Finset.card_insert_of_notMem hne]
  rw [Finset.card_image_of_injective _ Finset.singleton_injective]

/-- The coordinate ideal $P_S = (x_j : j \notin S)$ defining $V_S$ (`main.tex:195`). -/
noncomputable def coordIdeal (K : Type*) [CommRing K] {n : ℕ} (S : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span { f | ∃ j : Fin n, j ∉ S ∧ f = MvPolynomial.X j }

theorem coordIdeal_def (K : Type*) [CommRing K] {n : ℕ} (S : Finset (Fin n)) :
    coordIdeal K S = Ideal.span { f | ∃ j : Fin n, j ∉ S ∧ f = MvPolynomial.X j } := by rfl

/-- The coordinate subspace $V_S = V(x_j : j \notin S) \subseteq \mathbb{A}^n_K$
(`main.tex:195`). -/
noncomputable def coordSubspace (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n)) :
    Set (Fin n → K) :=
  MvPolynomial.zeroLocus K (coordIdeal K S)

theorem coordSubspace_def (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n)) :
    coordSubspace K S = MvPolynomial.zeroLocus K (coordIdeal K S) := by rfl

theorem mem_coordSubspace_iff {K : Type*} [Field K] {n : ℕ}
    {S : Finset (Fin n)} {x : Fin n → K} :
    x ∈ coordSubspace K S ↔ ∀ j : Fin n, j ∉ S → x j = 0 := by
  rw [coordSubspace_def, coordIdeal_def, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h j hj => by simpa using h _ ⟨j, hj, rfl⟩,
    by rintro h _ ⟨j, hj, rfl⟩; simpa using h j hj⟩

theorem coordSubspace_subset_singleLargeBlockSpace (K : Type*) [Field K] {n : ℕ}
    (S : Finset (Fin n)) :
    coordSubspace K S ⊆ singleLargeBlockSpace K S := fun x hx =>
  mem_singleLargeBlockSpace_iff.mpr fun i hi j hj => by
    rw [mem_coordSubspace_iff.mp hx i hi, mem_coordSubspace_iff.mp hx j hj]

/-- The coordinate function field $F_S = K(x_i : i \in S)$ (`main.tex:196`). -/
abbrev CoordFunField (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n)) :=
  FractionRing (MvPolynomial S K)

/-! ## Translation Stabilizer and Gradient Fibers (§5) -/

/-- The $A$-points of the translation stabilizer $\mathcal{T}(A) = \{v \in A^n :
e_d(x + v) = e_d(x) \text{ in } A[x]\}$ (`main.tex:540-542`). -/
def translationStabilizer (A : Type*) [CommRing A] (n d : ℕ) : Set (Fin n → A) :=
  { v | MvPolynomial.taylor v (MvPolynomial.esymm (Fin n) A d) =
      MvPolynomial.esymm (Fin n) A d }

theorem translationStabilizer_def (A : Type*) [CommRing A] (n d : ℕ) :
    translationStabilizer A n d =
      { v | MvPolynomial.taylor v (MvPolynomial.esymm (Fin n) A d) =
          MvPolynomial.esymm (Fin n) A d } := by rfl

theorem mem_translationStabilizer_iff {A : Type*} [CommRing A] {n d : ℕ} {v : Fin n → A} :
    v ∈ translationStabilizer A n d ↔
      MvPolynomial.taylor v (MvPolynomial.esymm (Fin n) A d) =
        MvPolynomial.esymm (Fin n) A d := by rfl

/-- The defining ideal $(\partial_1 e_d - a_1, \ldots, \partial_n e_d - a_n)$ of the gradient
fiber of $e_d$ over $a \in K^n$ (`main.tex:604-619`). -/
noncomputable def gradientFiberIdeal (K : Type*) [CommRing K] (n d : ℕ) (a : Fin n → K) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun i : Fin n =>
    MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d) - MvPolynomial.C (a i))

theorem gradientFiberIdeal_def (K : Type*) [CommRing K] (n d : ℕ) (a : Fin n → K) :
    gradientFiberIdeal K n d a =
      Ideal.span (Set.range fun i : Fin n =>
        MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d) - MvPolynomial.C (a i)) := by rfl

end Papers.arxiv_2610_00259
