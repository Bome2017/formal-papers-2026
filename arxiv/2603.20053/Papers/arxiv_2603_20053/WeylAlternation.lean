module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt McClinton, "On the $q$-multiplicity of
   sums of distinct simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$", arXiv:2603.20053 (v1),
   https://arxiv.org/abs/2603.20053 (`arXiv:2603.20053v1`). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20053.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic

/-!
# Weyl Alternation Sets and Products of Fibonacci Numbers

Formalization of Section 2 of Matt McClinton,
*"On the $q$-multiplicity of sums of distinct simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$"*
(`arXiv:2603.20053v1`), together with the cited Weyl alternation set identities of Harris (2012)
and Harry (2024) from Section 1.

## Main declarations

* `Papers.arxiv_2603_20053.slNonconsecProd`: canonical product $\prod_{i \in \mathcal{I}} s_i$
  of commuting simple reflections indexed by a finite set $\mathcal{I} \subseteq [1, r]$.
* `Papers.arxiv_2603_20053.prefix_mem_slAltSet_of_isReducedNatWord`: reduced-word prefix closure
  for $\mathcal{A}(\tilde{\alpha}_r, \mu)$.
* `Papers.arxiv_2603_20053.simpleRefl_notMem_slAltSet_iff`,
  `simpleRefl_mem_slAltSet_iff`: Proposition 2.1, for $I \subseteq [1, r]$ and $1 \le i \le r$,
  $s_i \notin \mathcal{A}(\tilde{\alpha}_r, \alpha_I) \iff i \in I \cup \{1, r\}$.
* `slWordProd_smul_slHighestRoot_add_slWeylVector`: Lemma 2.2, action of a nonconsecutive
  reflection word in
  $[2, r - 1]$ on $\tilde{\alpha}_r + \rho_r$.
* `notMem_slAltSet_of_consecutive_in_reducedWord`: Lemma 2.3, no element of
  $\mathcal{A}(\tilde{\alpha}_r, \alpha_I)$
  contains $s_{i+1} s_i$ or $s_i s_{i+1}$ in any reduced word expression.
* `Papers.arxiv_2603_20053.intervalCount_complement`: Lemma 2.4, exact
  interval count $n(I^c)$ in terms of $n(I)$ and membership of $1, r$ in $I$.
* `Papers.arxiv_2603_20053.slNonconsecProd_smul_slHighestRoot_add_slWeylVector`,
  `slNonconsecProd_dotAction_slHighestRoot`: Lemma 2.5, action of $\prod_{i \in \mathcal{I}} s_i$ on
  $\tilde{\alpha}_r + \rho_r$.
* `Papers.arxiv_2603_20053.mem_slAltSet_alphaSubset_iff`,
  `slAltSetEquivNonconsecutiveSubsets`: Theorem 2.6, explicit characterization and bijection for
  $\mathcal{A}(\tilde{\alpha}_r, \alpha_I)$, together with `mem_slAltSet_zero_iff`
  (`\label{pamela alternation result}`, Section 1 Eq. `(1)`) and
  `mem_slAltSet_alphaInterval_iff` (`\label{kim alternation result}`, Section 1 Eq. `(3)`).
* `Papers.arxiv_2603_20053.card_nonconsecutive_Icc_one` (`\label{prop: count is Fibonacci}`,
  Proposition 2.7) and `Papers.arxiv_2603_20053.card_slAltSet_alphaSubset`
  (`\label{size of the alt set}`, Corollary 1.3 / Section 2): Fibonacci product enumeration of
  $|\mathcal{A}(\tilde{\alpha}_r, \alpha_I)|$.

## Source correspondence

Corresponds to Section 2 (lines 164–368) and Section 1 equations `(1)`
(`\label{pamela alternation result}`, line 93) and `(3)` (`\label{kim alternation result}`,
line 102) in `weightmultpaper.tex` (`arXiv:2603.20053v1`).

## Formalization Notes

* In Corollary 1.3 (`\label{size of the alt set}`, lines 137–143 and 362–367), the interior gap
  factors $\ell_x = i_{x+1} - j_x + 1$ range over the $n(I) - 1$ adjacent interval pairs
  (`I.intervalPartition.zip I.intervalPartition.tail`), rather than $x \in [n(I)]$.
* In Lemma 2.4 (`\label{def:n(I^c)}`, line 228), the middle branch of the cases display repeats
  `$1 \notin I$ and $r \in I$` twice; as proved in Case 2 (line 245), the intended condition is
  `($1 \in I$ and $r \notin I$) or ($1 \notin I$ and $r \in I$)`.
See `README.md#formalization-notes` for details and counterexamples.
-/

public section

namespace Papers.arxiv_2603_20053

open TauCeti LieAlgebra LieAlgebra.SpecialLinear RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Canonical products of commuting simple reflections -/

/-- Canonical product $\prod_{i \in S} s_i$ in `slWeylGroup r`, defined by sorting `S : Finset ℕ`
in increasing order (`S.sort (· ≤ ·)`). Because nonconsecutive reflections commute
(`slSimpleRefl_commute`), any ordering of a nonconsecutive subset yields the same Weyl-group
element. -/
noncomputable def slNonconsecProd (r : ℕ) (S : Finset ℕ) : slWeylGroup r :=
  slWordProd r (S.sort (· ≤ ·))

theorem slNonconsecProd_def (r : ℕ) (S : Finset ℕ) :
    slNonconsecProd r S = slWordProd r (S.sort (· ≤ ·)) := by
  rw [slNonconsecProd]

@[simp]
theorem slNonconsecProd_empty (r : ℕ) : slNonconsecProd r ∅ = 1 := by
  simp [slNonconsecProd]

@[simp]
theorem slNonconsecProd_singleton (r i : ℕ) :
    slNonconsecProd r {i} = slSimpleRefl r i := by
  simp [slNonconsecProd]

private lemma pairwise_nonadj_of_isNonconsecutive {S : Finset ℕ} (hnc : S.IsNonconsecutive) :
    (S.sort (· ≤ ·)).Pairwise (fun x y ↦ x + 1 < y ∨ y + 1 < x) := by
  have hle := S.pairwise_sort (· ≤ ·)
  have hnd := S.sort_nodup (· ≤ ·)
  have hlt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hle.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hgap := (Finset.isNonconsecutive_iff_forall_add_two_le S).mp hnc
  rw [List.pairwise_iff_getElem] at hlt ⊢
  intro i j hi hj hij
  have hlt_ij := hlt i j hi hj hij
  have hiS : (S.sort (· ≤ ·))[i] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hjS : (S.sort (· ≤ ·))[j] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have h2 := hgap _ hiS _ hjS hlt_ij
  exact Or.inl (by omega)

private lemma sort_toFinset_eq (S : Finset ℕ) : (S.sort (· ≤ ·)).toFinset = S := by
  ext x; simp

private lemma pairwise_lt_of_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

private lemma eq_of_perm_of_pairwise_lt {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a l₁ ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil a l₁)
    | cons b l₂ =>
      obtain ⟨ha, h₁'⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb, h₂'⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha'
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (hb a ha') (not_lt_of_gt hlt)
        · rfl
        · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb'
          · exact absurd hgt (lt_irrefl _)
          · exact absurd (ha b hb') (not_lt_of_gt hgt)
      subst hab
      rw [ih (List.Perm.cons_inv hp) h₁' h₂']

private lemma sort_union_eq_append {S₁ S₂ : Finset ℕ}
    (hlt : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) :
    (S₁ ∪ S₂).sort (· ≤ ·) = S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·) := by
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (lt_irrefl x) (hlt x hx1 x hx2)
  have hnd_app : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Nodup := by
    rw [List.nodup_append]
    refine ⟨S₁.sort_nodup _, S₂.sort_nodup _, fun x hx1 y hy2 hxy ↦ ?_⟩
    subst hxy
    exact Finset.disjoint_left.mp hdisj ((Finset.mem_sort _).mp hx1) ((Finset.mem_sort _).mp hy2)
  have hperm := (List.perm_ext_iff_of_nodup ((S₁ ∪ S₂).sort_nodup (· ≤ ·)) hnd_app).mpr
    fun x ↦ by simp
  have hlt2 : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨pairwise_lt_of_sort S₁, pairwise_lt_of_sort S₂,
      fun a ha b hb ↦ hlt a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb)⟩
  exact eq_of_perm_of_pairwise_lt hperm (pairwise_lt_of_sort _) hlt2

/-- Multiplicativity of `slNonconsecProd` across separated unions (`∀ a ∈ S₁, ∀ b ∈ S₂, a < b`). -/
theorem slNonconsecProd_union_of_lt {r : ℕ} {S₁ S₂ : Finset ℕ}
    (hlt : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) :
    slNonconsecProd r (S₁ ∪ S₂) = slNonconsecProd r S₁ * slNonconsecProd r S₂ :=
  (slNonconsecProd_def r (S₁ ∪ S₂)).trans
    ((congrArg (slWordProd r) (sort_union_eq_append hlt)).trans
      ((slWordProd_append r _ _).trans
        ((congrArg (· * _) (slNonconsecProd_def r S₁).symm).trans
          (congrArg (_ * ·) (slNonconsecProd_def r S₂).symm))))

private lemma slWordProd_perm_of_commute {G : Type*} [Monoid G] (f : ℕ → G)
    {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) (hnd : l₁.Nodup)
    (hcomm : ∀ a ∈ l₁, ∀ b ∈ l₁, a ≠ b → Commute (f a) (f b)) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction hp with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hcomm' : ∀ a ∈ l₁, ∀ b ∈ l₁, a ≠ b → Commute (f a) (f b) :=
      fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
    simp only [List.map_cons, List.prod_cons, ih hnd' hcomm']
  | @swap x y l =>
    have hyx : y ≠ x := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hc : f y * f x = f x * f y :=
      hcomm y List.mem_cons_self x (List.mem_cons_of_mem y List.mem_cons_self) hyx
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, hc]
  | @trans l₁ l₂ l₃ hp₁₂ _ ih₁₂ ih₂₃ =>
    have hnd₂ : l₂.Nodup := hp₁₂.nodup_iff.mp hnd
    have hcomm₂ : ∀ a ∈ l₂, ∀ b ∈ l₂, a ≠ b → Commute (f a) (f b) :=
      fun a ha b hb ↦ hcomm a (hp₁₂.mem_iff.mpr ha) b (hp₁₂.mem_iff.mpr hb)
    exact (ih₁₂ hnd hcomm).trans (ih₂₃ hnd₂ hcomm₂)

/-- Any list `L` with no duplicate entries whose underlying finset `L.toFinset ⊆ [1, r]` is
nonconsecutive spells the exact same Weyl-group element as `slNonconsecProd r L.toFinset`. -/
theorem slWordProd_eq_slNonconsecProd_of_nodup {r : ℕ} {L : List ℕ} (hnd : L.Nodup)
    (hmem : ∀ x ∈ L, 1 ≤ x ∧ x ≤ r) (hnc : L.toFinset.IsNonconsecutive) :
    slWordProd r L = slNonconsecProd r L.toFinset := by
  classical
  have hperm : L.Perm (L.toFinset.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd (L.toFinset.sort_nodup (· ≤ ·))).mpr fun x ↦ by simp
  have hcomm_mem : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Commute (slSimpleRefl r x) (slSimpleRefl r y) := by
    intro x hx y hy hxy
    have hx' := hmem x hx
    have hy' := hmem y hy
    have hgap := (Finset.isNonconsecutive_iff_forall_add_two_le L.toFinset).mp hnc
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have h2 := hgap x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hlt
      exact slSimpleRefl_commute hx'.1 hx'.2 hy'.1 hy'.2 (Or.inl (by omega))
    · exact absurd rfl hxy
    · have h2 := hgap y (List.mem_toFinset.mpr hy) x (List.mem_toFinset.mpr hx) hgt
      exact slSimpleRefl_commute hx'.1 hx'.2 hy'.1 hy'.2 (Or.inr (by omega))
  rw [slNonconsecProd_def, slWordProd_def, slWordProd_def]
  exact slWordProd_perm_of_commute (slSimpleRefl r) hperm hnd hcomm_mem

/-! ### Simple-root coordinate expansions and nonconsecutive dot-action formulas -/

private lemma exists_isKostantPartition_alphaSubset {r : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 r) :
    ∃ c, IsKostantPartition (slRootSystem r) (slBase r) (alphaSubset r S) c := by
  let d : ℕ → ℕ := fun k ↦ if k ∈ S then 1 else 0
  have hsum : alphaSubset r S = ∑ k ∈ Finset.Icc 1 r, (d k : ℂ) • alphaSimple r k :=
    alphaSubset_eq_sum_indicator hS d (fun _ _ ↦ rfl)
  rw [hsum]
  exact exists_isKostantPartition_of_natCoeffs d

/-! ### Action of nonconsecutive simple reflections on $\tilde{\alpha}_r + \rho_r$
(Lemma 2.2 `\label{lemma: spit out the alphas}` & Lemma 2.5 `\label{lemma: alphas get spit out}`) -/

/-- For any list $L = [x_1, \dots, x_m]$ of pairwise nonconsecutive integers in $[2, r - 1]$,
$(s_{x_1} \cdots s_{x_m})(\tilde{\alpha}_r + \rho_r) = \tilde{\alpha}_r + \rho_r -
\sum_{k=1}^m \alpha_{x_k}$. -/
theorem slWordProd_smul_slHighestRoot_add_slWeylVector {r : ℕ} (L : List ℕ)
    (hL_mem : ∀ x ∈ L, x ∈ Finset.Icc 2 (r - 1))
    (hL_pw : L.Pairwise (fun x y ↦ x + 1 < y ∨ y + 1 < x)) :
    slWordProd r L • (slHighestRoot r + slWeylVector r) =
      slHighestRoot r + slWeylVector r - (L.map (alphaSimple r)).sum := by
  have hmem' : ∀ x ∈ L, 2 ≤ x ∧ x + 1 ≤ r := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hL_mem x hx)
    exact ⟨hx'.1, by omega⟩
  have hnd : L.Nodup := hL_pw.imp fun h ↦ by omega
  have hdot := slWordProd_dotAction_slHighestRoot_of_nonadj L hmem' hL_pw
  rw [← slDotAction_add_slWeylVector, hdot, alphaSubset_def, List.sum_toFinset _ hnd]
  abel

/-- For any nonconsecutive subset $S \subseteq [2, r - 1]$, the commuting product
$\sigma = \prod_{i \in S} s_i$ satisfies $\sigma \cdot \tilde{\alpha}_r = \tilde{\alpha}_r -
\alpha_S$. -/
theorem slNonconsecProd_dotAction_slHighestRoot {r : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 2 (r - 1)) (hS_nc : S.IsNonconsecutive) :
    slDotAction r (slNonconsecProd r S) (slHighestRoot r) =
      slHighestRoot r - alphaSubset r S := by
  have hmem : ∀ x ∈ S.sort (· ≤ ·), 2 ≤ x ∧ x + 1 ≤ r := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hS_sub ((Finset.mem_sort (· ≤ ·)).mp hx))
    exact ⟨hx'.1, by omega⟩
  rw [slNonconsecProd_def,
    slWordProd_dotAction_slHighestRoot_of_nonadj (S.sort (· ≤ ·)) hmem
      (pairwise_nonadj_of_isNonconsecutive hS_nc),
    sort_toFinset_eq]

/-- For any nonconsecutive subset $S \subseteq [2, r - 1] \setminus I$, the commuting product
$\sigma = \prod_{i \in S} s_i$ satisfies
$\sigma(\tilde{\alpha}_r + \rho_r) = \tilde{\alpha}_r + \rho_r - \sum_{i \in S} \alpha_i$. -/
theorem slNonconsecProd_smul_slHighestRoot_add_slWeylVector {r : ℕ} {I S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 2 (r - 1) \ I) (hS_nc : S.IsNonconsecutive) :
    slNonconsecProd r S • (slHighestRoot r + slWeylVector r) =
      slHighestRoot r + slWeylVector r - ∑ i ∈ S, alphaSimple r i := by
  have hS_icc : S ⊆ Finset.Icc 2 (r - 1) :=
    fun x hx ↦ (Finset.mem_sdiff.mp (hS_sub hx)).1
  rw [← slDotAction_add_slWeylVector, slNonconsecProd_dotAction_slHighestRoot hS_icc hS_nc,
    alphaSubset_def]
  abel

/-- Action of $\prod_{x \in S} s_x$ on $\alpha_k$ when $S \subseteq [2, r - 1]$ is nonconsecutive
and $k \notin S$. -/
theorem slNonconsecProd_smul_alphaSimple {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 2 (r - 1)) (hS_nc : S.IsNonconsecutive)
    (hkS : k ∉ S) :
    slNonconsecProd r S • alphaSimple r k =
      alphaSimple r k + ∑ x ∈ S.filter (fun x ↦ k + 1 = x ∨ x + 1 = k), alphaSimple r x := by
  have hmem : ∀ x ∈ S.sort (· ≤ ·), 2 ≤ x ∧ x + 1 ≤ r := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hS_sub ((Finset.mem_sort (· ≤ ·)).mp hx))
    exact ⟨hx'.1, by omega⟩
  have hk_sort : k ∉ S.sort (· ≤ ·) := fun h ↦ hkS ((Finset.mem_sort (· ≤ ·)).mp h)
  rw [slNonconsecProd_def,
    slWordProd_smul_alphaSimple_of_nonadj hk1 hkr (S.sort (· ≤ ·)) hmem
      (pairwise_nonadj_of_isNonconsecutive hS_nc) hk_sort,
    sort_toFinset_eq]

/-- Injectivity of `S ↦ slNonconsecProd r S` on nonconsecutive subsets of `[2, r - 1]`. -/
theorem slNonconsecProd_injOn (r : ℕ) :
    Set.InjOn (slNonconsecProd r) ↑(Finset.Icc 2 (r - 1)).nonconsecutiveSubsets := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, Finset.mem_nonconsecutiveSubsets_iff] at hS₁ hS₂
  have hd₁ := slNonconsecProd_dotAction_slHighestRoot (r := r) hS₁.1 hS₁.2
  have hd₂ := slNonconsecProd_dotAction_slHighestRoot (r := r) hS₂.1 hS₂.2
  rw [heq] at hd₁
  have hsub_eq : alphaSubset r S₁ = alphaSubset r S₂ :=
    sub_right_injective (hd₁.symm.trans hd₂)
  have hS₁_icc : S₁ ⊆ Finset.Icc 1 r := fun x hx ↦
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hS₁.1 hx)).1; omega,
      by have := (Finset.mem_Icc.mp (hS₁.1 hx)).2; omega⟩
  have hS₂_icc : S₂ ⊆ Finset.Icc 1 r := fun x hx ↦
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hS₂.1 hx)).1; omega,
      by have := (Finset.mem_Icc.mp (hS₂.1 hx)).2; omega⟩
  let d₁ : ℕ → ℕ := fun k ↦ if k ∈ S₁ then 1 else 0
  let d₂ : ℕ → ℕ := fun k ↦ if k ∈ S₂ then 1 else 0
  have heq_d : ∑ k ∈ Finset.Icc 1 r, (d₁ k : ℂ) • alphaSimple r k =
      ∑ k ∈ Finset.Icc 1 r, (d₂ k : ℂ) • alphaSimple r k :=
    (alphaSubset_eq_sum_indicator hS₁_icc d₁ (fun _ _ ↦ rfl)).symm.trans
      (hsub_eq.trans (alphaSubset_eq_sum_indicator hS₂_icc d₂ (fun _ _ ↦ rfl)))
  have hdiff : ∑ k ∈ Finset.Icc 1 r,
      ((d₁ k : ℂ) - (d₂ k : ℂ)) • alphaSimple r k = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact heq_d
  ext k
  by_cases hk : k ∈ Finset.Icc 1 r
  · have hk' := Finset.mem_Icc.mp hk
    have hc := coeff_eq_zero_of_sum_alphaSimple_eq_zero r _ hdiff hk'.1 hk'.2
    dsimp [d₁, d₂] at hc
    by_cases hk1 : k ∈ S₁ <;> by_cases hk2 : k ∈ S₂ <;> simp [hk1, hk2] at hc ⊢
  · exact ⟨fun h1 ↦ absurd (hS₁_icc h1) hk, fun h2 ↦ absurd (hS₂_icc h2) hk⟩

/-! ### Reduced-word prefix closure and characterization of the alternation set -/

private lemma isReducedNatWord_of_append {r : ℕ} {L₁ : List ℕ} {k : ℕ}
    (hred : IsReducedNatWord r (L₁ ++ [k])) : IsReducedNatWord r L₁ := by
  obtain ⟨hmem_all, hlen_all⟩ := (isReducedNatWord_iff r (L₁ ++ [k])).mp hred
  refine (isReducedNatWord_iff r L₁).mpr ⟨fun i hi ↦ hmem_all i (List.mem_append_left _ hi), ?_⟩
  have hle1 := slLength_slWordProd_le r L₁ (fun i hi ↦ hmem_all i (List.mem_append_left _ hi))
  have hk_mem := hmem_all k (by simp)
  have hle2 : slLength r (slWordProd r (L₁ ++ [k])) ≤
      slLength r (slWordProd r L₁) + slLength r (slSimpleRefl r k) := by
    rw [slWordProd_append_singleton]
    exact slLength_mul_le r _ _
  rw [hlen_all, slLength_slSimpleRefl hk_mem.1 hk_mem.2, List.length_append,
    List.length_singleton] at hle2
  omega

private lemma step_dotAction_slHighestRoot_of_append_reduced {r : ℕ} {L : List ℕ} {k : ℕ}
    (hred : IsReducedNatWord r (L ++ [k])) :
    ∃ (m : ℕ) (γ : (slCartan r).root), 1 ≤ m ∧
      γ ∈ posRootsFinset (slRootSystem r) (slBase r) ∧
      slDotAction r (slWordProd r L) (slHighestRoot r) =
        slDotAction r (slWordProd r (L ++ [k])) (slHighestRoot r) +
          m • (slRootSystem r).root γ := by
  obtain ⟨hmem_all, _⟩ := (isReducedNatWord_iff r (L ++ [k])).mp hred
  have hk_mem : 1 ≤ k ∧ k ≤ r := hmem_all k (by simp)
  have hnot_inv := notMem_inversions_of_append_reduced hred
  have hk_pos : (slBase r).IsPos (slSimpleIdx r ⟨k - 1, by omega⟩) :=
    (slBase r).isPos_of_mem_support (slSimpleIdx_mem_support r ⟨k - 1, by omega⟩)
  let γ : (slCartan r).root :=
    (slRootSystem r).weylGroupToPerm (slWordProd r L) (slSimpleIdx r ⟨k - 1, by omega⟩)
  have hγ_pos : γ ∈ posRootsFinset (slRootSystem r) (slBase r) := by
    rw [mem_posRootsFinset, mem_posRoots]
    by_contra hneg
    exact hnot_inv ((mem_inversions (slRootSystem r) (slBase r) _ _).mpr ⟨hk_pos, hneg⟩)
  let m : ℕ := if r = 1 then 3 else if k = 1 ∨ k = r then 2 else 1
  have hm_pos : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
  refine ⟨m, γ, hm_pos, hγ_pos, ?_⟩
  have hprod := slWordProd_append_singleton r L k
  have hdot := slDotAction_mul_slSimpleRefl_slHighestRoot hk_mem.1 hk_mem.2 (slWordProd r L)
  rw [← hprod, slWordProd_smul_root_slSimpleIdx hk_mem.1 hk_mem.2] at hdot
  have hdot' : slDotAction r (slWordProd r (L ++ [k])) (slHighestRoot r) =
      slDotAction r (slWordProd r L) (slHighestRoot r) - m • (slRootSystem r).root γ := hdot
  rw [hdot', sub_add_cancel]

/-- **Reduced-word prefix closure** on $\mathcal{A}(\tilde{\alpha}_r, \mu)$: if
`L₁ ++ L₂` is a reduced word whose product lies in $\mathcal{A}(\tilde{\alpha}_r, \mu)$, then
the prefix product `slWordProd r L₁` also lies in $\mathcal{A}(\tilde{\alpha}_r, \mu)$. -/
theorem prefix_mem_slAltSet_of_isReducedNatWord {r : ℕ} {mu : slWeight r}
    {L₁ L₂ : List ℕ} (hred : IsReducedNatWord r (L₁ ++ L₂))
    (hmem : slWordProd r (L₁ ++ L₂) ∈ slAltSet r (slHighestRoot r) mu) :
    slWordProd r L₁ ∈ slAltSet r (slHighestRoot r) mu := by
  induction L₂ using List.reverseRecOn with
  | nil => simpa using hmem
  | append_singleton L₂ k ih =>
    have hred_assoc : IsReducedNatWord r ((L₁ ++ L₂) ++ [k]) := by simpa using hred
    have hmem_assoc : slWordProd r ((L₁ ++ L₂) ++ [k]) ∈ slAltSet r (slHighestRoot r) mu := by
      simpa using hmem
    refine ih (isReducedNatWord_of_append hred_assoc) ?_
    obtain ⟨m, γ, _, hγ_pos, hstep⟩ := step_dotAction_slHighestRoot_of_append_reduced hred_assoc
    rw [mem_slAltSet] at hmem_assoc ⊢
    obtain ⟨c₁, hc₁⟩ := hmem_assoc
    obtain ⟨c₂, hc₂⟩ := nsmul_root_isKostantPartition hγ_pos m
    refine ⟨c₁ + c₂, ?_⟩
    have hrew : slDotAction r (slWordProd r (L₁ ++ L₂)) (slHighestRoot r) - mu =
        (slDotAction r (slWordProd r ((L₁ ++ L₂) ++ [k])) (slHighestRoot r) - mu) +
          m • (slRootSystem r).root γ := by
      rw [hstep]; abel
    rw [hrew]
    exact add_isKostantPartition hc₁ hc₂

private lemma toFinset_sort_erase_append_singleton {S : Finset ℕ} {k : ℕ} (hkS : k ∈ S) :
    ((S.erase k).sort (· ≤ ·) ++ [k]).toFinset = S := by
  ext x
  simp only [List.toFinset_append, sort_toFinset_eq, List.toFinset_cons, List.toFinset_nil,
    Finset.insert_empty, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2 ▸ hkS),
    fun h ↦ if hxk : x = k then Or.inr hxk else Or.inl ⟨hxk, h⟩⟩

private lemma cancel_duplicate_in_nonconsec_append {r k : ℕ} {L : List ℕ}
    (hnd_L : L.Nodup) (hmem_L : ∀ x ∈ L, 1 ≤ x ∧ x ≤ r)
    (hnc_L : L.toFinset.IsNonconsecutive) (hk_mem : 1 ≤ k ∧ k ≤ r)
    (hred : IsReducedNatWord r (L ++ [k])) : k ∉ L := by
  intro hkL
  have hkS : k ∈ L.toFinset := List.mem_toFinset.mpr hkL
  let E := L.toFinset.erase k
  have hnd_app : (E.sort (· ≤ ·) ++ [k]).Nodup := by
    rw [List.nodup_append]
    refine ⟨E.sort_nodup (· ≤ ·), List.nodup_singleton k, fun x hx1 y hy2 hxy ↦ ?_⟩
    have hyk : y = k := List.mem_singleton.mp hy2
    subst hyk; subst hxy
    exact (Finset.notMem_erase x L.toFinset) ((Finset.mem_sort (· ≤ ·)).mp hx1)
  have hmem_er : ∀ x ∈ E.sort (· ≤ ·), 1 ≤ x ∧ x ≤ r := fun x hx ↦
    hmem_L x (List.mem_toFinset.mp (Finset.mem_of_mem_erase ((Finset.mem_sort (· ≤ ·)).mp hx)))
  have hmem_app : ∀ x ∈ E.sort (· ≤ ·) ++ [k], 1 ≤ x ∧ x ≤ r := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hmem_er x hx1
    · rw [List.mem_singleton.mp hx2]; exact hk_mem
  have htoF := toFinset_sort_erase_append_singleton hkS
  have hnc_app : (E.sort (· ≤ ·) ++ [k]).toFinset.IsNonconsecutive := by rwa [htoF]
  have heq_app := slWordProd_eq_slNonconsecProd_of_nodup hnd_app hmem_app hnc_app
  have heq_app' : slWordProd r (E.sort (· ≤ ·)) * slSimpleRefl r k =
      slNonconsecProd r L.toFinset :=
    (slWordProd_append_singleton r (E.sort (· ≤ ·)) k).symm.trans
      (heq_app.trans (congrArg (slNonconsecProd r) htoF))
  have hL_eq := slWordProd_eq_slNonconsecProd_of_nodup hnd_L hmem_L hnc_L
  have hprod_cancel : slWordProd r (L ++ [k]) = slWordProd r (E.sort (· ≤ ·)) := by
    have h1 : slWordProd r (L ++ [k]) =
        (slWordProd r (E.sort (· ≤ ·)) * slSimpleRefl r k) * slSimpleRefl r k :=
      (slWordProd_append_singleton r L k).trans
        (congrArg (· * slSimpleRefl r k) (hL_eq.trans heq_app'.symm))
    exact h1.trans ((mul_assoc _ _ _).trans
      ((congrArg (slWordProd r (E.sort (· ≤ ·)) * ·) (slSimpleRefl_mul_self r k)).trans
        (mul_one _)))
  have hle_er := slLength_slWordProd_le r (E.sort (· ≤ ·)) hmem_er
  have hlen_red := ((isReducedNatWord_iff r (L ++ [k])).mp hred).2
  rw [← hprod_cancel, hlen_red, Finset.length_sort, Finset.card_erase_of_mem hkS,
    List.toFinset_card_of_nodup hnd_L, List.length_append, List.length_singleton] at hle_er
  omega

/-- Every reduced word `L` spelling an element of $\mathcal{A}(\tilde{\alpha}_r, \alpha_I)$
($I \subseteq [1, r]$) has no duplicate letters, has all letters in $[2, r - 1] \setminus I$, and
its underlying set `L.toFinset` is nonconsecutive. -/
theorem reducedNatWord_structure_of_mem_slAltSet {r : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) {L : List ℕ} (hred : IsReducedNatWord r L)
    (hmem : slWordProd r L ∈ slAltSet r (slHighestRoot r) (alphaSubset r I)) :
    L.Nodup ∧ (∀ x ∈ L, x ∈ Finset.Icc 2 (r - 1) \ I) ∧ L.toFinset.IsNonconsecutive := by
  classical
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L k ih =>
    have hred_L := isReducedNatWord_of_append hred
    have hmem_L := prefix_mem_slAltSet_of_isReducedNatWord hred hmem
    obtain ⟨hnd_L, hsub_L, hnc_L⟩ := ih hred_L hmem_L
    have hmem_all := ((isReducedNatWord_iff r (L ++ [k])).mp hred).1
    have hmem_L1 := ((isReducedNatWord_iff r L).mp hred_L).1
    have hk_mem : 1 ≤ k ∧ k ≤ r := hmem_all k (by simp)
    have hk_notMem_L := cancel_duplicate_in_nonconsec_append hnd_L hmem_L1 hnc_L hk_mem hred
    have hS_sub2 : L.toFinset ⊆ Finset.Icc 2 (r - 1) :=
      fun x hx ↦ (Finset.mem_sdiff.mp (hsub_L x (List.mem_toFinset.mp hx))).1
    have hS_disjI : Disjoint L.toFinset I :=
      Finset.disjoint_left.mpr fun x hxL hxI ↦
        (Finset.mem_sdiff.mp (hsub_L x (List.mem_toFinset.mp hxL))).2 hxI
    have hL_eq := slWordProd_eq_slNonconsecProd_of_nodup hnd_L hmem_L1 hnc_L
    let mN : ℕ := if r = 1 then 3 else if k = 1 ∨ k = r then 2 else 1
    let m : ℤ := (mN : ℤ)
    let A : Finset ℕ := L.toFinset.filter (fun x ↦ k + 1 = x ∨ x + 1 = k)
    have hdot_Lk : slDotAction r (slWordProd r (L ++ [k])) (slHighestRoot r) =
        slHighestRoot r - alphaSubset r L.toFinset -
          mN • (alphaSimple r k + alphaSubset r A) := by
      have hprod : slWordProd r (L ++ [k]) = slNonconsecProd r L.toFinset * slSimpleRefl r k :=
        (slWordProd_append_singleton r L k).trans (congrArg (· * slSimpleRefl r k) hL_eq)
      have hd := slDotAction_mul_slSimpleRefl_slHighestRoot hk_mem.1 hk_mem.2
        (slNonconsecProd r L.toFinset)
      have hsmul : slNonconsecProd r L.toFinset • alphaSimple r k =
          alphaSimple r k + alphaSubset r A :=
        (slNonconsecProd_smul_alphaSimple hk_mem.1 hk_mem.2 hS_sub2 hnc_L
          (by simpa using hk_notMem_L)).trans
          (congrArg (alphaSimple r k + ·) (alphaSubset_def r A).symm)
      exact (congrArg (fun w ↦ slDotAction r w (slHighestRoot r)) hprod).trans
        (hd.trans
          ((congrArg (· - _) (slNonconsecProd_dotAction_slHighestRoot hS_sub2 hnc_L)).trans
            (congrArg (_ - ·) (congrArg (mN • ·) hsmul))))
    obtain ⟨c, hc⟩ := mem_slAltSet.mp hmem
    rw [hdot_Lk] at hc
    let d : ℕ → ℤ := fun j ↦
      1 - (if j ∈ L.toFinset then 1 else 0) - (if j = k then m else 0) -
        (if j ∈ A then m else 0) - (if j ∈ I then 1 else 0)
    have hS_sub1 : L.toFinset ⊆ Finset.Icc 1 r := fun x hx ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hS_sub2 hx)).1; omega,
        by have := (Finset.mem_Icc.mp (hS_sub2 hx)).2; omega⟩
    have hA_sub1 : A ⊆ Finset.Icc 1 r := fun x hx ↦ hS_sub1 (Finset.mem_filter.mp hx).1
    let dS : ℕ → ℕ := fun j ↦ if j ∈ L.toFinset then 1 else 0
    let dI : ℕ → ℕ := fun j ↦ if j ∈ I then 1 else 0
    let dA : ℕ → ℕ := fun j ↦ if j ∈ A then 1 else 0
    let d1 : ℕ → ℕ := fun _ ↦ 1
    have hexp : slHighestRoot r - alphaSubset r L.toFinset -
        mN • (alphaSimple r k + alphaSubset r A) - alphaSubset r I =
        ∑ j ∈ Finset.Icc 1 r, (d j : ℂ) • alphaSimple r j := by
      rw [slHighestRoot_def, ← alphaSubset_Icc,
        alphaSubset_eq_sum_indicator le_rfl d1 (fun _ hj ↦ (ite_eq_left hj).symm),
        alphaSubset_eq_sum_indicator hS_sub1 dS (fun _ _ ↦ rfl),
        alphaSubset_eq_sum_indicator hI dI (fun _ _ ↦ rfl),
        nsmul_add, ← Nat.cast_smul_eq_nsmul ℂ mN, ← Nat.cast_smul_eq_nsmul ℂ mN,
        alphaSubset_eq_sum_indicator hA_sub1 dA (fun _ _ ↦ rfl), Finset.smul_sum]
      have hk_sum : (mN : ℂ) • alphaSimple r k =
          ∑ j ∈ Finset.Icc 1 r, ((if j = k then m else 0 : ℤ) : ℂ) • alphaSimple r j := by
        simp only [m, Int.cast_ite, Int.cast_natCast, Int.cast_zero, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_Icc, hk_mem.1, hk_mem.2, and_self, ↓reduceIte]
      rw [hk_sum]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [d, d1, dS, dI, dA, m]
      by_cases hjS : j ∈ L.toFinset <;> by_cases hjk : j = k <;>
        by_cases hjA : j ∈ A <;> by_cases hjI : j ∈ I <;>
        simp [hjS, hjk, hjA, hjI, sub_smul] <;> abel
    rw [hexp] at hc
    have hdk_nonneg := coeff_nonneg_of_isKostantPartition d hc hk_mem.1 hk_mem.2
    have hk_notS : k ∉ L.toFinset := by simpa using hk_notMem_L
    have hk_notA : k ∉ A := fun h ↦ hk_notS (Finset.mem_filter.mp h).1
    have hk_bounds : 2 ≤ k ∧ k ≤ r - 1 ∧ k ∉ I := by
      dsimp [d, m, mN] at hdk_nonneg
      simp only [hk_notS, hk_notA, ↓reduceIte] at hdk_nonneg
      by_cases hr1 : r = 1
      · simp only [hr1, ↓reduceIte] at hdk_nonneg; split_ifs at hdk_nonneg <;> omega
      · by_cases hk1r : k = 1 ∨ k = r
        · simp only [hr1, hk1r, ↓reduceIte] at hdk_nonneg; split_ifs at hdk_nonneg <;> omega
        · simp only [hr1, hk1r, ↓reduceIte] at hdk_nonneg
          refine ⟨by omega, by omega, fun h ↦ ?_⟩
          simp only [h, ↓reduceIte] at hdk_nonneg; omega
    have hA_empty : A = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hxA ↦ ?_
      have hxS : x ∈ L.toFinset := (Finset.mem_filter.mp hxA).1
      have hx1r := Finset.mem_Icc.mp (hS_sub1 hxS)
      have hdx_nonneg := coeff_nonneg_of_isKostantPartition d hc hx1r.1 hx1r.2
      have hx_ne_k : x ≠ k := fun h ↦ hk_notS (h ▸ hxS)
      have hx_notI : x ∉ I := Finset.disjoint_left.mp hS_disjI hxS
      have hm_eq1 : m = 1 := by
        dsimp [m, mN]
        have hr1 : r ≠ 1 := by omega
        have hk1r : ¬ (k = 1 ∨ k = r) := by omega
        simp [hr1, hk1r]
      dsimp [d] at hdx_nonneg
      simp only [hxS, hx_ne_k, hxA, hx_notI, hm_eq1, ↓reduceIte] at hdx_nonneg; omega
    refine ⟨List.nodup_append.mpr ⟨hnd_L, List.nodup_singleton k, fun x hxL y hyk hxy ↦
      hk_notMem_L ((hxy.trans (List.mem_singleton.mp hyk)) ▸ hxL)⟩, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hx with hxL | hxk
      · exact hsub_L x hxL
      · rw [List.mem_singleton.mp hxk]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hk_bounds.1, hk_bounds.2.1⟩, hk_bounds.2.2⟩
    · have htoF : (L ++ [k]).toFinset = insert k L.toFinset := by ext x; simp
      rw [htoF, Finset.isNonconsecutive_insert_iff]
      refine ⟨hnc_L, fun hk1 ↦ ?_, fun b hb hbk ↦ ?_⟩
      · have hmemA : k + 1 ∈ A := Finset.mem_filter.mpr ⟨hk1, Or.inl rfl⟩
        simp [hA_empty] at hmemA
      · have hmemA : b ∈ A := Finset.mem_filter.mpr ⟨hb, Or.inr hbk⟩
        simp [hA_empty] at hmemA

/-- Exact Coxeter length of `slNonconsecProd r S` for any nonconsecutive `S ⊆ [2, r - 1]`. -/
theorem slLength_slNonconsecProd {r : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 2 (r - 1)) (hS_nc : S.IsNonconsecutive) :
    slLength r (slNonconsecProd r S) = S.card := by
  have hmem_alt : slNonconsecProd r S ∈ slAltSet r (slHighestRoot r) 0 := by
    rw [mem_slAltSet, slNonconsecProd_dotAction_slHighestRoot hS_sub hS_nc, sub_zero]
    have hS1 : S ⊆ Finset.Icc 1 r := fun x hx ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hS_sub hx)).1; omega,
        by have := (Finset.mem_Icc.mp (hS_sub hx)).2; omega⟩
    rw [slHighestRoot_def, ← alphaSubset_Icc, ← alphaSubset_sdiff hS1]
    exact exists_isKostantPartition_alphaSubset Finset.sdiff_subset
  obtain ⟨L, hLw, hred⟩ := exists_reducedNatWord r (slNonconsecProd r S)
  obtain ⟨hmem_L1, hlen_L⟩ := (isReducedNatWord_iff r L).mp hred
  have hmem_L : slWordProd r L ∈ slAltSet r (slHighestRoot r) (alphaSubset r ∅) := by
    simpa [hLw] using hmem_alt
  obtain ⟨hnd, hsub, hnc⟩ :=
    reducedNatWord_structure_of_mem_slAltSet (Finset.empty_subset _) hred hmem_L
  have hS' : L.toFinset ⊆ Finset.Icc 2 (r - 1) :=
    fun x hx ↦ (Finset.mem_sdiff.mp (hsub x (List.mem_toFinset.mp hx))).1
  have heq_prod : slNonconsecProd r L.toFinset = slNonconsecProd r S := by
    rw [← slWordProd_eq_slNonconsecProd_of_nodup hnd hmem_L1 hnc, hLw]
  have hset_eq : L.toFinset = S :=
    slNonconsecProd_injOn r
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hS', hnc⟩))
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hS_sub, hS_nc⟩))
      heq_prod
  rw [← hLw, hlen_L, ← List.toFinset_card_of_nodup hnd, hset_eq]

/-- Weyl sign of `slNonconsecProd r S` for any nonconsecutive `S ⊆ [2, r - 1]`. -/
theorem slSign_slNonconsecProd {r : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 2 (r - 1)) (hS_nc : S.IsNonconsecutive) :
    (slSign r (slNonconsecProd r S) : ℤ) = (-1 : ℤ) ^ S.card := by
  rw [slSign_eq_neg_one_pow_slLength, slLength_slNonconsecProd hS_sub hS_nc]

/-! ### Characterization of $\mathcal{A}(\tilde{\alpha}_r, \alpha_I)$
(Proposition 2.1 `\label{prop: no s1 sr}`, Lemma 2.3 `\label{lemma:consecutivegeneral}`,
Theorem 2.6 `\label{thm:whats in the alt set}`, Section 1 Eq. `(1)`
`\label{pamela alternation result}`, and Section 1 Eq. `(3)` `\label{kim alternation result}`) -/

/-- If a reduced word expression `L` for $\sigma \in W$ contains `[i + 1, i]` or `[i, i + 1]` as a
subword (`List.Sublist`, including any contiguous subword `List.Infix`), then
$\sigma \notin \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$. -/
theorem notMem_slAltSet_of_consecutive_in_reducedWord {r i : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) {w : slWeylGroup r} {L : List ℕ}
    (hLw : slWordProd r L = w) (hred : IsReducedNatWord r L)
    (hconsec : List.Sublist [i + 1, i] L ∨ List.Sublist [i, i + 1] L) :
    w ∉ slAltSet r (slHighestRoot r) (alphaSubset r I) := by
  intro hw
  rw [← hLw] at hw
  obtain ⟨_, _, hnc⟩ := reducedNatWord_structure_of_mem_slAltSet hI hred hw
  have hnc' := (Finset.isNonconsecutive_def L.toFinset).mp hnc
  rcases hconsec with h1 | h2
  · exact hnc' i (List.mem_toFinset.mpr (h1.subset (by simp)))
      (List.mem_toFinset.mpr (h1.subset (by simp)))
  · exact hnc' i (List.mem_toFinset.mpr (h2.subset (by simp)))
      (List.mem_toFinset.mpr (h2.subset (by simp)))

/-- For any $I \subseteq [1, r]$, $\sigma \in \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$ if and only
if $\sigma = \prod_{i \in S} s_i$ (`slNonconsecProd r S`) for some (possibly empty, giving
$\sigma = 1$) nonconsecutive subset $S \subseteq [2, r - 1] \setminus I$. -/
theorem mem_slAltSet_alphaSubset_iff {r : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) {w : slWeylGroup r} :
    w ∈ slAltSet r (slHighestRoot r) (alphaSubset r I) ↔
      ∃ S ∈ (Finset.Icc 2 (r - 1) \ I).nonconsecutiveSubsets, w = slNonconsecProd r S := by
  constructor
  · intro hw
    obtain ⟨L, rfl, hred⟩ := exists_reducedNatWord r w
    obtain ⟨hmem_L1, _⟩ := (isReducedNatWord_iff r L).mp hred
    obtain ⟨hnd, hsub, hnc⟩ := reducedNatWord_structure_of_mem_slAltSet hI hred hw
    refine ⟨L.toFinset, Finset.mem_nonconsecutiveSubsets_iff.mpr
      ⟨fun x hx ↦ hsub x (List.mem_toFinset.mp hx), hnc⟩,
      slWordProd_eq_slNonconsecProd_of_nodup hnd hmem_L1 hnc⟩
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_nonconsecutiveSubsets_iff] at hS
    have hS2 : S ⊆ Finset.Icc 2 (r - 1) := fun x hx ↦ (Finset.mem_sdiff.mp (hS.1 hx)).1
    have hS1 : S ⊆ Finset.Icc 1 r := fun x hx ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hS2 hx)).1; omega,
        by have := (Finset.mem_Icc.mp (hS2 hx)).2; omega⟩
    have hdisj : Disjoint S I := Finset.disjoint_left.mpr fun x hxS hxI ↦
      (Finset.mem_sdiff.mp (hS.1 hxS)).2 hxI
    rw [mem_slAltSet, slNonconsecProd_dotAction_slHighestRoot hS2 hS.2]
    have hrew : slHighestRoot r - alphaSubset r S - alphaSubset r I =
        alphaSubset r (Finset.Icc 1 r \ (S ∪ I)) := by
      rw [alphaSubset_sdiff (Finset.union_subset hS1 hI), alphaSubset_Icc, ← slHighestRoot_def,
        alphaSubset_union hdisj]
      abel
    rw [hrew]
    exact exists_isKostantPartition_alphaSubset Finset.sdiff_subset

/-- For $I \subseteq [1, r]$ and $1 \le i \le r$, $s_i \in \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$
if and only if $i \notin I \cup \{1, r\}$. -/
theorem simpleRefl_mem_slAltSet_iff {r i : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    slSimpleRefl r i ∈ slAltSet r (slHighestRoot r) (alphaSubset r I) ↔
      i ∉ I ∪ ({1, r} : Finset ℕ) := by
  constructor
  · intro hmem
    have hred : IsReducedNatWord r [i] := (isReducedNatWord_iff r [i]).mpr
      ⟨fun x hx ↦ (List.mem_singleton.mp hx) ▸ ⟨hi1, hir⟩,
       by simp [slLength_slSimpleRefl hi1 hir]⟩
    have hmem_L : slWordProd r [i] ∈ slAltSet r (slHighestRoot r) (alphaSubset r I) := by
      simpa using hmem
    obtain ⟨_, hsub, _⟩ := reducedNatWord_structure_of_mem_slAltSet hI hred hmem_L
    have hi_sdiff := Finset.mem_sdiff.mp (hsub i List.mem_cons_self)
    have hi_2r := Finset.mem_Icc.mp hi_sdiff.1
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hi_sdiff.2, by omega, by omega⟩
  · intro hi_good
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hi_good
    rw [mem_slAltSet_alphaSubset_iff hI]
    exact ⟨{i}, Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨Finset.singleton_subset_iff.mpr
      (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hi_good.1⟩),
      Finset.isNonconsecutive_singleton i⟩, (slNonconsecProd_singleton r i).symm⟩

/-- For $I \subseteq [1, r]$ and $1 \le i \le r$,
$s_i \notin \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$ if and only if $i \in I \cup \{1, r\}$. -/
theorem simpleRefl_notMem_slAltSet_iff {r i : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    slSimpleRefl r i ∉ slAltSet r (slHighestRoot r) (alphaSubset r I) ↔
      i ∈ I ∪ ({1, r} : Finset ℕ) := by
  rw [simpleRefl_mem_slAltSet_iff hI hi1 hir, not_not]

private noncomputable def toSlAltSet {r : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 r)
    (S : (Finset.Icc 2 (r - 1) \ I).nonconsecutiveSubsets) :
    slAltSet r (slHighestRoot r) (alphaSubset r I) :=
  ⟨slNonconsecProd r S.1, (mem_slAltSet_alphaSubset_iff hI).mpr ⟨S.1, S.2, rfl⟩⟩

private lemma toSlAltSet_bijective {r : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) :
    Function.Bijective (toSlAltSet hI) := by
  constructor
  · intro S₁ S₂ h
    apply Subtype.ext
    have h1 := Finset.mem_nonconsecutiveSubsets_iff.mp S₁.2
    have h2 := Finset.mem_nonconsecutiveSubsets_iff.mp S₂.2
    have hsub1 : S₁.1 ⊆ Finset.Icc 2 (r - 1) := fun x hx ↦ (Finset.mem_sdiff.mp (h1.1 hx)).1
    have hsub2 : S₂.1 ⊆ Finset.Icc 2 (r - 1) := fun x hx ↦ (Finset.mem_sdiff.mp (h2.1 hx)).1
    have hval : slNonconsecProd r S₁.1 = slNonconsecProd r S₂.1 := congrArg Subtype.val h
    exact slNonconsecProd_injOn r
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hsub1, h1.2⟩))
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hsub2, h2.2⟩))
      hval
  · rintro ⟨w, hw⟩
    obtain ⟨S, hS, rfl⟩ := (mem_slAltSet_alphaSubset_iff hI).mp hw
    exact ⟨⟨S, hS⟩, rfl⟩

/-- Explicit bijection between `(Finset.Icc 2 (r - 1) \ I).nonconsecutiveSubsets` and the Weyl
alternation set `slAltSet r (slHighestRoot r) (alphaSubset r I)`. -/
noncomputable def slAltSetEquivNonconsecutiveSubsets {r : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) :
    (Finset.Icc 2 (r - 1) \ I).nonconsecutiveSubsets ≃
      slAltSet r (slHighestRoot r) (alphaSubset r I) :=
  Equiv.ofBijective (toSlAltSet hI) (toSlAltSet_bijective hI)

@[simp]
theorem coe_slAltSetEquivNonconsecutiveSubsets {r : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r)
    (S : (Finset.Icc 2 (r - 1) \ I).nonconsecutiveSubsets) :
    ((slAltSetEquivNonconsecutiveSubsets hI S : slAltSet r (slHighestRoot r) (alphaSubset r I)) :
      slWeylGroup r) = slNonconsecProd r S.1 := by
  have h1 : slAltSetEquivNonconsecutiveSubsets hI S = toSlAltSet hI S :=
    Equiv.ofBijective_apply (toSlAltSet hI) (toSlAltSet_bijective hI) S
  have h2 : (toSlAltSet hI S : slWeylGroup r) = slNonconsecProd r S.1 := rfl
  exact (congrArg Subtype.val h1).trans h2

/-- The zero-weight Weyl alternation set $\mathcal{A}(\tilde{\alpha}_r, 0)$ consists of the
products $\prod_{i \in S} s_i$ over nonconsecutive subsets $S \subseteq [2, r - 1]$. -/
theorem mem_slAltSet_zero_iff {r : ℕ} {w : slWeylGroup r} :
    w ∈ slAltSet r (slHighestRoot r) 0 ↔
      ∃ S ∈ (Finset.Icc 2 (r - 1)).nonconsecutiveSubsets, w = slNonconsecProd r S := by
  have h := mem_slAltSet_alphaSubset_iff (r := r) (I := ∅) (Finset.empty_subset _) (w := w)
  simpa using h

/-- For $1 \le i \le j \le r$, the positive-root Weyl alternation set
$\mathcal{A}(\tilde{\alpha}_r, \alpha_{i,j})$ consists of products $\prod_{k \in S} s_k$ over
nonconsecutive subsets $S \subseteq [2, i - 1] \cup [j + 1, r - 1]$. -/
theorem mem_slAltSet_alphaInterval_iff {r i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) {w : slWeylGroup r} :
    w ∈ slAltSet r (slHighestRoot r) (alphaInterval r i j) ↔
      ∃ S ∈ (Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1)).nonconsecutiveSubsets,
        w = slNonconsecProd r S := by
  have hsub : Finset.Icc i j ⊆ Finset.Icc 1 r :=
    fun x hx ↦ Finset.mem_Icc.mpr ⟨le_trans hi (Finset.mem_Icc.mp hx).1,
      le_trans (Finset.mem_Icc.mp hx).2 hj⟩
  have hset : Finset.Icc 2 (r - 1) \ Finset.Icc i j =
      Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union]; omega
  rw [← alphaSubset_Icc, mem_slAltSet_alphaSubset_iff hsub, hset]

/-! ### Complement interval counts and Fibonacci enumeration
(Lemma 2.4 `\label{def:n(I^c)}`, Proposition 2.7 `\label{prop: count is Fibonacci}`, and
Corollary 1.3 `\label{size of the alt set}`) -/

/-- For any nonempty $I \subseteq [1, r]$, the interval count $n(I^c)$ of $I^c = [1, r] \setminus I$
equals $n(I) - 1$ if $1, r \in I$; $n(I)$ if ($1 \in I \land r \notin I$) or
($1 \notin I \land r \in I$); and $n(I) + 1$ if $1, r \notin I$. -/
theorem intervalCount_complement {r : ℕ} {I : Finset ℕ}
    (hI_sub : I ⊆ Finset.Icc 1 r) (hI_ne : I.Nonempty) :
    (Finset.Icc 1 r \ I).intervalCount =
      if 1 ∈ I ∧ r ∈ I then I.intervalCount - 1
      else if (1 ∈ I ∧ r ∉ I) ∨ (1 ∉ I ∧ r ∈ I) then I.intervalCount
      else I.intervalCount + 1 := by
  rw [Finset.intervalCount_sdiff_Icc_one hI_sub hI_ne]
  have hpos : 0 < I.intervalCount := Finset.intervalCount_pos_iff.mpr hI_ne
  by_cases h1 : 1 ∈ I <;> by_cases hr : r ∈ I <;> simp [h1, hr] <;> omega

/-- The number of nonconsecutive subsets of $\{1, \dots, n\}$ is $F_{n+2}$. -/
theorem card_nonconsecutive_Icc_one (n : ℕ) :
    (Finset.Icc 1 n).nonconsecutiveSubsets.card = Nat.fib (n + 2) :=
  Finset.card_nonconsecutiveSubsets_Icc_one n

/-- For any nonempty $I \subseteq [1, r]$ ($r \ge 1$) with canonical interval partition
$I = [i_1, j_1] \sqcup \dots \sqcup [i_{n(I)}, j_{n(I)}]$,
\[
  |\mathcal{A}(\tilde{\alpha}_r, \alpha_I)|
    = F_{i_1} \cdot \left(\prod_{x=1}^{n(I)-1} F_{i_{x+1} - j_x + 1}\right) \cdot
      F_{r - j_{n(I)} + 1}.
\] -/
theorem card_slAltSet_alphaSubset {r : ℕ} {I : Finset ℕ}
    (hI_sub : I ⊆ Finset.Icc 1 r) (hI_ne : I.Nonempty) :
    (slAltSet r (slHighestRoot r) (alphaSubset r I)).card =
      Nat.fib (I.intervalPartition.head (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).1 *
      ((I.intervalPartition.zip I.intervalPartition.tail).map
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ Nat.fib (pq.2.1 - pq.1.2 + 1))).prod *
      Nat.fib (r -
        (I.intervalPartition.getLast
          (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).2 + 1) := by
  have ⟨x, hx⟩ := hI_ne
  have hr1 : 1 ≤ r := by have := Finset.mem_Icc.mp (hI_sub hx); omega
  have hcard : (slAltSet r (slHighestRoot r) (alphaSubset r I)).card =
      (Finset.Icc 2 (r - 1) \ I).nonconsecutiveSubsets.card := by
    simpa using (Fintype.card_congr (slAltSetEquivNonconsecutiveSubsets hI_sub)).symm
  rw [hcard, Finset.card_nonconsecutiveSubsets_Icc_two_sub_one_sdiff hr1 hI_sub hI_ne]

end Papers.arxiv_2603_20053
