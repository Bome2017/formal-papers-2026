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

public import Papers.arxiv_2603_20053.PartitionFactorization

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Block Alternating Sums and $q$-Multiplicity of Two Outer Positive Roots

Formalization of cited Section 1 formulas (Harris Eq. `(2)` and Harry Eq. `(4)`), boundary and
interior block alternating sums, and Theorem 1.4 in Section 3 of Matt McClinton, *"On the
$q$-multiplicity of sums of
distinct simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$"* (`arXiv:2603.20053v1`):

* `slQMult_alphaSubset_eq_sum_nonconsecutive`: rewriting $m_q(\tilde{\alpha}_r, \alpha_I)$ over
  nonconsecutive subsets $S \subseteq [2, r - 1] \setminus I$.
* `slQMult_zero`: Harris (2012), Section 1 Eq. `(2)`,
  $m_q(\tilde{\alpha}_r, 0) = \sum_{t=1}^r X^t$.
* `sum_nonconsec_interior_interval_eq_slQMult_zero`: interior alternating sum on $[a, b]$ equals
  $m_q(\tilde{\alpha}_{b - a + 1}, 0) = \sum_{t=1}^{b - a + 1} X^t$.
* `sum_nonconsec_left_edge`, `sum_nonconsec_right_edge`: left- and right-edge block sums evaluate
  to $X^b$ and $X^{r - a + 1}$.
* `slQMult_alphaInterval`: Harry (2024), Section 1 Eq. `(4)`,
  $m_q(\tilde{\alpha}_r, \alpha_{i,j}) = X^{r - j + i - 1}$ for $1 \le i \le j \le r$.
* `sum_nonconsec_middle_gap`: interior gap block sum evaluates to $X^{b - a + 1} - X^{b - a}$ via
  the Section 3 $j = 1$, $j = 2$, and $j \ge 3$ four-set partition $A, B, C, D$.
* `slQMult_sum_two_outer_intervals`: Theorem 1.4 / Section 3,
  $m_q(\tilde{\alpha}_r, \alpha_{1,i} + \alpha_{i+j+1,r}) = X^j - X^{j-1}$.

## Source correspondence

Corresponds to Section 1 equations `(2)` and `(4)` (lines 97–109, 147–154) and Section 3
(lines 403–692) of `weightmultpaper.tex` (`arXiv:2603.20053v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_20053

open TauCeti LieAlgebra LieAlgebra.SpecialLinear RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Alternating-sum reduction and Harris (2012) Equation `(2)` -/

/-- Rewriting $m_q(\tilde{\alpha}_r, \alpha_I)$ directly as an alternating sum over nonconsecutive
subsets $S \subseteq [2, r - 1] \setminus I$:
\[
  m_q(\tilde{\alpha}_r, \alpha_I)
    = \sum_{S \in \mathrm{NC}([2, r - 1] \setminus I)}
        (-1)^{|S|}\, \wp_q(\alpha_{[1, r] \setminus (I \cup S)}).
\] -/
theorem slQMult_alphaSubset_eq_sum_nonconsecutive {r : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) :
    slQMult r (slHighestRoot r) (alphaSubset r I) =
      ∑ S ∈ (Finset.Icc 2 (r - 1) \ I).nonconsecutiveSubsets,
        (-1 : ℤ) ^ S.card • slWPQ r (alphaSubset r (Finset.Icc 1 r \ (I ∪ S))) := by
  rw [slQMult_eq_sum_slAltSet]
  symm
  refine Finset.sum_bij (fun S _ ↦ slNonconsecProd r S)
    (fun S hS ↦ (mem_slAltSet_alphaSubset_iff hI).mpr ⟨S, hS, rfl⟩)
    (fun S₁ hS₁ S₂ hS₂ h ↦ ?_)
    (fun w hw ↦ ?_)
    (fun S hS ↦ ?_)
  · obtain ⟨h1, hnc1⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₁
    obtain ⟨h2, hnc2⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₂
    exact slNonconsecProd_injOn r
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr
        ⟨fun x hx ↦ (Finset.mem_sdiff.mp (h1 hx)).1, hnc1⟩))
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr
        ⟨fun x hx ↦ (Finset.mem_sdiff.mp (h2 hx)).1, hnc2⟩))
      h
  · obtain ⟨S, hS, rfl⟩ := (mem_slAltSet_alphaSubset_iff hI).mp hw
    exact ⟨S, hS, rfl⟩
  · obtain ⟨hsub_S, hnc_S⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS
    have hS2 : S ⊆ Finset.Icc 2 (r - 1) := fun x hx ↦ (Finset.mem_sdiff.mp (hsub_S hx)).1
    have hS1 : S ⊆ Finset.Icc 1 r := fun x hx ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hS2 hx)).1; omega,
        by have := (Finset.mem_Icc.mp (hS2 hx)).2; omega⟩
    have hdisj : Disjoint I S := Finset.disjoint_right.mpr fun x hxS hxI ↦
      (Finset.mem_sdiff.mp (hsub_S hxS)).2 hxI
    symm
    rw [slSign_slNonconsecProd hS2 hnc_S, slNonconsecProd_dotAction_slHighestRoot hS2 hnc_S]
    have hrew : slHighestRoot r - alphaSubset r S - alphaSubset r I =
        alphaSubset r (Finset.Icc 1 r \ (I ∪ S)) := by
      rw [alphaSubset_sdiff (Finset.union_subset hI hS1), alphaSubset_Icc, ← slHighestRoot_def,
        alphaSubset_union hdisj]
      abel
    rw [hrew]

/-- For every positive rank $r \ge 1$, the zero-weight $q$-multiplicity in the adjoint
representation of $\mathfrak{sl}_{r+1}(\mathbb{C})$ is $m_q(\tilde{\alpha}_r, 0) =
\sum_{t=1}^r X^t$. -/
theorem slQMult_zero (r : ℕ) [NeZero r] :
    slQMult r (slHighestRoot r) 0 = ∑ t ∈ Finset.Icc 1 r, (Polynomial.X : Polynomial ℤ) ^ t := by
  have hr_pos : 1 ≤ r := Nat.succ_le_of_lt (NeZero.pos r)
  revert ‹NeZero r›
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro _
    rw [← alphaSubset_empty r, slQMult_alphaSubset_eq_sum_nonconsecutive (Finset.empty_subset _)]
    simp only [Finset.sdiff_empty, Finset.empty_union]
    rcases eq_or_lt_of_le hr_pos with rfl | hr2
    · have hemp : Finset.Icc 2 (1 - 1) = ∅ := by decide
      rw [hemp, Finset.nonconsecutiveSubsets_empty, Finset.sum_singleton]
      simp [slWPQ_alphaSimple le_rfl le_rfl]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr2) with rfl | hr3
      · have hemp : Finset.Icc 2 (2 - 1) = ∅ := by decide
        rw [hemp, Finset.nonconsecutiveSubsets_empty, Finset.sum_singleton]
        have h12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
        simp only [Finset.card_empty, pow_zero, one_smul, Finset.sdiff_empty, alphaSubset_Icc,
          slWPQ_alphaInterval_eq (r := 2) (i := 1) (j := 2) le_rfl (by omega) le_rfl]
        rw [h12, Finset.sum_pair (by decide)]
        ring
      · set NC := (Finset.Icc 2 (r - 1)).nonconsecutiveSubsets
        have hemp_mem : (∅ : Finset ℕ) ∈ NC := Finset.mem_nonconsecutiveSubsets_iff.mpr
          ⟨Finset.empty_subset _, Finset.isNonconsecutive_empty⟩
        rw [← Finset.insert_erase hemp_mem, Finset.sum_insert (Finset.notMem_erase _ _)]
        have h0_term : (-1 : ℤ) ^ (∅ : Finset ℕ).card •
            slWPQ r (alphaSubset r (Finset.Icc 1 r \ ∅)) =
            Polynomial.X * (Polynomial.X + 1) ^ (r - 1) := by
          simp [alphaSubset_Icc, slWPQ_alphaInterval_eq le_rfl hr_pos le_rfl]
        rw [h0_term]
        let maxMap : Finset ℕ → ℕ := fun S ↦ if h : S.Nonempty then S.max' h else 0
        have hmaps : ∀ S ∈ NC.erase ∅, maxMap S ∈ Finset.Icc 2 (r - 1) := by
          intro S hS
          obtain ⟨hS_ne0, hS_nc⟩ := Finset.mem_erase.mp hS
          have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_ne0
          dsimp only [maxMap]; rw [dite_eq_left hS_ne]
          exact (Finset.mem_nonconsecutiveSubsets_iff.mp hS_nc).1 (Finset.max'_mem S hS_ne)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hfiber : ∀ k ∈ Finset.Icc 2 (r - 1),
            (∑ S ∈ (NC.erase ∅).filter (fun S ↦ maxMap S = k),
              (-1 : ℤ) ^ S.card • slWPQ r (alphaSubset r (Finset.Icc 1 r \ S))) =
            -(slQMult (k - 1) (slHighestRoot (k - 1)) 0 *
                (Polynomial.X * (Polynomial.X + 1) ^ (r - k - 1))) := by
          intro k hk
          have hk_bounds := Finset.mem_Icc.mp hk
          rw [← alphaSubset_empty (k - 1),
            slQMult_alphaSubset_eq_sum_nonconsecutive (Finset.empty_subset _),
            Finset.sum_mul, ← Finset.sum_neg_distrib]
          simp only [Finset.sdiff_empty, Finset.empty_union]
          symm
          refine Finset.sum_bij (fun S' _ ↦ insert k S')
            (fun S' hS' ↦ ?_)
            (fun S₁' hS₁' S₂' hS₂' heq ↦ ?_)
            (fun S hS ↦ ?_)
            (fun S' hS' ↦ ?_)
          · obtain ⟨hS'_sub, hS'_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS'
            have hins_sub : insert k S' ⊆ Finset.Icc 2 (r - 1) := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hk
              · have := Finset.mem_Icc.mp (hS'_sub hx')
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hins_nc : (insert k S').IsNonconsecutive := by
              rw [Finset.isNonconsecutive_insert_iff]
              refine ⟨hS'_nc, fun hk1 ↦ ?_, fun b hb hbk ↦ ?_⟩
              · have := Finset.mem_Icc.mp (hS'_sub hk1); omega
              · have := Finset.mem_Icc.mp (hS'_sub hb); omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨Finset.insert_ne_empty k S',
               Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hins_sub, hins_nc⟩⟩, ?_⟩
            have hne : (insert k S').Nonempty := Finset.insert_nonempty k S'
            dsimp only [maxMap]; rw [dite_eq_left hne]
            refine le_antisymm ?_ (Finset.le_max' _ k (Finset.mem_insert_self k S'))
            refine Finset.max'_le _ _ _ fun x hx ↦ ?_
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact le_rfl
            · have := Finset.mem_Icc.mp (hS'_sub hx'); omega
          · obtain ⟨h1, _⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₁'
            obtain ⟨h2, _⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₂'
            have hk1 : k ∉ S₁' := fun h ↦ by have := Finset.mem_Icc.mp (h1 h); omega
            have hk2 : k ∉ S₂' := fun h ↦ by have := Finset.mem_Icc.mp (h2 h); omega
            rw [← Finset.erase_insert hk1, ← Finset.erase_insert hk2, heq]
          · obtain ⟨hS_er, hmax⟩ := Finset.mem_filter.mp hS
            obtain ⟨hS_ne0, hS_nc_mem⟩ := Finset.mem_erase.mp hS_er
            obtain ⟨hS_sub, hS_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS_nc_mem
            have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_ne0
            dsimp only [maxMap] at hmax; rw [dite_eq_left hS_ne] at hmax
            have hkS : k ∈ S := hmax ▸ Finset.max'_mem S hS_ne
            refine ⟨S.erase k, Finset.mem_nonconsecutiveSubsets_iff.mpr
              ⟨fun x hx ↦ ?_, hS_nc.subset (Finset.erase_subset _ _)⟩, Finset.insert_erase hkS⟩
            obtain ⟨hx_ne, hxS⟩ := Finset.mem_erase.mp hx
            have hx_le : x ≤ k := hmax ▸ Finset.le_max' S x hxS
            have hx_ne_k1 : x ≠ k - 1 := fun h ↦ by
              have hadd : x + 1 = k := by omega
              exact (Finset.isNonconsecutive_def S).mp hS_nc x hxS (hadd ▸ hkS)
            have hx2 := (Finset.mem_Icc.mp (hS_sub hxS)).1
            exact Finset.mem_Icc.mpr ⟨hx2, by omega⟩
          · obtain ⟨hS'_sub, _⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS'
            have hk_not : k ∉ S' := fun h ↦ by have := Finset.mem_Icc.mp (hS'_sub h); omega
            have hsplit : Finset.Icc 1 r \ insert k S' =
                (Finset.Icc 1 (k - 1) \ S') ∪ Finset.Icc (k + 1) r := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨⟨hx1, hxr⟩, hx_not⟩
                have hxk : x ≠ k := fun h ↦ hx_not (Or.inl h)
                have hxS' : x ∉ S' := fun h ↦ hx_not (Or.inr h)
                rcases lt_or_gt_of_ne hxk with hlt | hgt
                · exact Or.inl ⟨⟨hx1, by omega⟩, hxS'⟩
                · exact Or.inr ⟨by omega, hxr⟩
              · rintro (⟨⟨hx1, hxk⟩, hxS'⟩ | ⟨hxk, hxr⟩)
                · exact ⟨⟨hx1, by omega⟩, fun h ↦ h.elim (by omega) hxS'⟩
                · refine ⟨⟨by omega, hxr⟩, fun h ↦ h.elim (by omega) (fun hxS' ↦ ?_)⟩
                  have := Finset.mem_Icc.mp (hS'_sub hxS'); omega
            have hsep : ∀ a ∈ Finset.Icc 1 (k - 1) \ S',
                ∀ b ∈ Finset.Icc (k + 1) r, a + 1 < b := by
              intro a ha b hb
              have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).2
              have := (Finset.mem_Icc.mp hb).1
              omega
            have hsub1_r : Finset.Icc 1 (k - 1) \ S' ⊆ Finset.Icc 1 r := fun x hx ↦
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1,
                by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2; omega⟩
            have hsub2_r : Finset.Icc (k + 1) r ⊆ Finset.Icc 1 r := fun x hx ↦
              Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx).1; omega,
                (Finset.mem_Icc.mp hx).2⟩
            have hrk := slWPQ_alphaSubset_shift_rank (r := r) (t := k - 1) (k := 0)
              (S := Finset.Icc 1 (k - 1) \ S') Finset.sdiff_subset (by omega)
            have hmap0 : (Finset.Icc 1 (k - 1) \ S').map (addRightEmbedding 0) =
                Finset.Icc 1 (k - 1) \ S' := by
              ext x; simp
            rw [hmap0] at hrk
            rw [Finset.card_insert_of_notMem hk_not, pow_succ, mul_neg, mul_one, neg_smul,
              hsplit, slWPQ_alphaSubset_union_of_separated hsub1_r hsub2_r hsep, hrk,
              alphaSubset_Icc r (k + 1) r,
              slWPQ_alphaInterval_eq (by omega) (by omega) le_rfl,
              show r - (k + 1) = r - k - 1 by omega, zsmul_eq_mul, zsmul_eq_mul]
            ring
        rw [Finset.sum_congr rfl fun k hk ↦ by
          have hk_b := Finset.mem_Icc.mp hk
          let _ : NeZero (k - 1) := ⟨by omega⟩
          rw [hfiber k hk, ih (k - 1) (by omega) (by omega)]]
        clear hfiber hmaps maxMap hemp_mem NC ih
        have htele : ∀ n : ℕ, 3 ≤ n →
            (Polynomial.X : Polynomial ℤ) * (Polynomial.X + 1) ^ (n - 1) +
              ∑ k ∈ Finset.Icc 2 (n - 1),
                -((∑ t ∈ Finset.Icc 1 (k - 1), (Polynomial.X : Polynomial ℤ) ^ t) *
                  (Polynomial.X * (Polynomial.X + 1) ^ (n - k - 1))) =
            ∑ t ∈ Finset.Icc 1 n, (Polynomial.X : Polynomial ℤ) ^ t := by
          intro n hn3
          induction n, hn3 using Nat.le_induction with
          | base =>
            have h22 : Finset.Icc 2 (3 - 1) = {2} := by decide
            have h11 : Finset.Icc 1 (2 - 1) = {1} := by decide
            have h13 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
            rw [h22, Finset.sum_singleton, h11, Finset.sum_singleton, h13,
              Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
            ring
          | succ n hn ih_n =>
            have hstep_lhs :
                (Polynomial.X : Polynomial ℤ) * (Polynomial.X + 1) ^ (n + 1 - 1) +
                  ∑ k ∈ Finset.Icc 2 (n + 1 - 1),
                    -((∑ t ∈ Finset.Icc 1 (k - 1), (Polynomial.X : Polynomial ℤ) ^ t) *
                      (Polynomial.X * (Polynomial.X + 1) ^ (n + 1 - k - 1))) =
                (Polynomial.X + 1) *
                  ((Polynomial.X : Polynomial ℤ) * (Polynomial.X + 1) ^ (n - 1) +
                    ∑ k ∈ Finset.Icc 2 (n - 1),
                      -((∑ t ∈ Finset.Icc 1 (k - 1), (Polynomial.X : Polynomial ℤ) ^ t) *
                        (Polynomial.X * (Polynomial.X + 1) ^ (n - k - 1)))) -
                  Polynomial.X *
                    ∑ t ∈ Finset.Icc 1 (n - 1), (Polynomial.X : Polynomial ℤ) ^ t := by
              have hn_sub : n + 1 - 1 = n := by omega
              rw [hn_sub, show Finset.Icc 2 n = Finset.Icc 2 ((n - 1) + 1) by
                  congr 1; omega,
                Finset.sum_Icc_succ_top (by omega), show (n - 1) + 1 = n by omega]
              have hlast_exp : n + 1 - n - 1 = 0 := by omega
              rw [hlast_exp, pow_zero, mul_one, mul_add, Finset.mul_sum]
              have hcongr : ∑ k ∈ Finset.Icc 2 (n - 1),
                  -((∑ t ∈ Finset.Icc 1 (k - 1), (Polynomial.X : Polynomial ℤ) ^ t) *
                    (Polynomial.X * (Polynomial.X + 1) ^ (n + 1 - k - 1))) =
                  ∑ k ∈ Finset.Icc 2 (n - 1),
                    (Polynomial.X + 1) *
                      (-((∑ t ∈ Finset.Icc 1 (k - 1), (Polynomial.X : Polynomial ℤ) ^ t) *
                        (Polynomial.X * (Polynomial.X + 1) ^ (n - k - 1)))) := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                have hk' := Finset.mem_Icc.mp hk
                have hexp_k : n + 1 - k - 1 = (n - k - 1) + 1 := by omega
                rw [hexp_k, pow_succ]; ring
              have hexp_0 : (Polynomial.X : Polynomial ℤ) * (Polynomial.X + 1) ^ n =
                  (Polynomial.X + 1) * (Polynomial.X * (Polynomial.X + 1) ^ (n - 1)) := by
                conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
                ring
              rw [hcongr, hexp_0]; ring
            rw [hstep_lhs, ih_n]
            have hsum_n : ∑ t ∈ Finset.Icc 1 n, (Polynomial.X : Polynomial ℤ) ^ t =
                (∑ t ∈ Finset.Icc 1 (n - 1), Polynomial.X ^ t) + Polynomial.X ^ n := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega]
              rw [Finset.sum_Icc_succ_top (by omega), show n - 1 + 1 = n by omega]
            have hsum_n1 : ∑ t ∈ Finset.Icc 1 (n + 1), (Polynomial.X : Polynomial ℤ) ^ t =
                (∑ t ∈ Finset.Icc 1 (n - 1), Polynomial.X ^ t) + Polynomial.X ^ n +
                  Polynomial.X ^ (n + 1) := by
              rw [Finset.sum_Icc_succ_top (by omega), hsum_n]
            rw [hsum_n, hsum_n1, pow_succ]; ring
        exact htele r hr3

/-! ### Interior, left-edge, and right-edge block sums and Harry (2024) Equation `(4)` -/

/-- The alternating sum
$\sum_{S \in \mathrm{NC}([a + 1, b - 1])} (-1)^{|S|} \wp_q(\alpha_{[a, b] \setminus S})$ over
interior nonconsecutive subsets of $[a, b] \subseteq [1, r]$ ($1 \le a \le b \le r$) equals
$m_q(\tilde{\alpha}_{b - a + 1}, 0) = \sum_{t=1}^{b - a + 1} X^t$. -/
theorem sum_nonconsec_interior_interval_eq_slQMult_zero {r a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    (∑ S ∈ (Finset.Icc (a + 1) (b - 1)).nonconsecutiveSubsets,
      (-1 : ℤ) ^ S.card • slWPQ r (alphaSubset r (Finset.Icc a b \ S))) =
      ∑ t ∈ Finset.Icc 1 (b - a + 1), (Polynomial.X : Polynomial ℤ) ^ t := by
  let m := b - a + 1
  let _ : NeZero m := ⟨by omega⟩
  rw [← slQMult_zero m, ← alphaSubset_empty m,
    slQMult_alphaSubset_eq_sum_nonconsecutive (Finset.empty_subset _)]
  simp only [Finset.sdiff_empty, Finset.empty_union]
  have hmap_U : (Finset.Icc 2 (m - 1)).map (addRightEmbedding (a - 1)) =
      Finset.Icc (a + 1) (b - 1) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hy⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - (a - 1), ⟨by omega, by omega⟩, by omega⟩⟩
  symm
  refine Finset.sum_bij (fun S₀ _ ↦ S₀.map (addRightEmbedding (a - 1)))
    (fun S₀ hS₀ ↦ ?_)
    (fun S₁ _ S₂ _ h ↦ Finset.map_injective (addRightEmbedding (a - 1)) h)
    (fun S hS ↦ ?_)
    (fun S₀ _ ↦ ?_)
  · obtain ⟨hsub, hnc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₀
    rw [← hmap_U, Finset.mem_nonconsecutiveSubsets_iff,
      Finset.isNonconsecutive_map_addRightEmbedding]
    exact ⟨Finset.map_subset_map.mpr hsub, hnc⟩
  · rw [← hmap_U] at hS
    let S₀ := (Finset.nonconsecutiveSubsetsShiftEquiv (Finset.Icc 2 (m - 1)) (a - 1)).symm ⟨S, hS⟩
    refine ⟨S₀.1, S₀.2, ?_⟩
    have heq := congrArg Subtype.val ((Finset.nonconsecutiveSubsetsShiftEquiv
      (Finset.Icc 2 (m - 1)) (a - 1)).apply_symm_apply ⟨S, hS⟩)
    rwa [Finset.coe_nonconsecutiveSubsetsShiftEquiv_apply] at heq
  · rw [Finset.card_map]
    congr 1
    have hsdiff_map : (Finset.Icc 1 m \ S₀).map (addRightEmbedding (a - 1)) =
        Finset.Icc a b \ S₀.map (addRightEmbedding (a - 1)) := by
      rw [Finset.map_sdiff]
      congr 1
      ext y
      simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply]
      exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hy⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨hy1, hy2⟩ ↦ ⟨y - (a - 1), ⟨by omega, by omega⟩, by omega⟩⟩
    rw [← hsdiff_map, slWPQ_alphaSubset_shift_rank Finset.sdiff_subset (by omega)]

/-- Splitting `U.nonconsecutiveSubsets` by membership of the right endpoint `b` when
`U ⊆ Finset.Icc a b`. -/
private lemma sum_nonconsec_split_max {M : Type*} [AddCommGroup M] {a b : ℕ} {U : Finset ℕ}
    (hU : U ⊆ Finset.Icc a b) (hbU : b ∈ U) (f : Finset ℕ → M) :
    (∑ S ∈ U.nonconsecutiveSubsets, f S) =
      (∑ S ∈ (U.erase b).nonconsecutiveSubsets, f S) +
      (∑ S' ∈ (U.filter (fun x ↦ x + 2 ≤ b)).nonconsecutiveSubsets, f (insert b S')) := by
  have hpart : (U.nonconsecutiveSubsets.filter (fun S ↦ b ∉ S)) ∪
      (U.nonconsecutiveSubsets.filter (fun S ↦ b ∈ S)) = U.nonconsecutiveSubsets :=
    (Finset.union_comm _ _).trans
      (Finset.filter_union_filter_not_eq (fun S ↦ b ∈ S) U.nonconsecutiveSubsets)
  have hdisj : Disjoint (U.nonconsecutiveSubsets.filter (fun S ↦ b ∉ S))
      (U.nonconsecutiveSubsets.filter (fun S ↦ b ∈ S)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  rw [← hpart, Finset.sum_union hdisj]
  congr 1
  · have h1 : U.nonconsecutiveSubsets.filter (fun S ↦ b ∉ S) =
        (U.erase b).nonconsecutiveSubsets := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_nonconsecutiveSubsets_iff, Finset.subset_erase]
      tauto
    rw [h1]
  · symm
    refine Finset.sum_bij (fun S' _ ↦ insert b S')
      (fun S' hS' ↦ ?_)
      (fun S₁' hS₁' S₂' hS₂' heq ↦ ?_)
      (fun S hS ↦ ?_)
      (fun _ _ ↦ rfl)
    · obtain ⟨hS'_sub, hS'_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS'
      refine Finset.mem_filter.mpr ⟨Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨fun x hx ↦ ?_, ?_⟩,
        Finset.mem_insert_self b S'⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hbU
        · exact (Finset.mem_filter.mp (hS'_sub hx')).1
      · rw [Finset.isNonconsecutive_insert_iff]
        refine ⟨hS'_nc, fun hb1 ↦ ?_, fun x hx _ ↦ ?_⟩
        · have := (Finset.mem_Icc.mp (hU (Finset.mem_filter.mp (hS'_sub hb1)).1)).2; omega
        · have := (Finset.mem_filter.mp (hS'_sub hx)).2; omega
    · obtain ⟨h1, _⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₁'
      obtain ⟨h2, _⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₂'
      have hb1 : b ∉ S₁' := fun h ↦ by have := (Finset.mem_filter.mp (h1 h)).2; omega
      have hb2 : b ∉ S₂' := fun h ↦ by have := (Finset.mem_filter.mp (h2 h)).2; omega
      rw [← Finset.erase_insert hb1, ← Finset.erase_insert hb2, heq]
    · obtain ⟨hS_nc_mem, hbS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hS_sub, hS_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS_nc_mem
      refine ⟨S.erase b, Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨fun x hx ↦ ?_,
        hS_nc.subset (Finset.erase_subset _ _)⟩, Finset.insert_erase hbS⟩
      obtain ⟨hxb, hxS⟩ := Finset.mem_erase.mp hx
      have hxU := hS_sub hxS
      have hxb_le := (Finset.mem_Icc.mp (hU hxU)).2
      have hx1 : x + 1 ≠ b := fun h ↦ (Finset.isNonconsecutive_def S).mp hS_nc x hxS (h ▸ hbS)
      exact Finset.mem_filter.mpr ⟨hxU, by omega⟩

/-- Splitting `U.nonconsecutiveSubsets` by membership of the left endpoint `a` when
`U ⊆ Finset.Icc a b`. -/
private lemma sum_nonconsec_split_min {M : Type*} [AddCommGroup M] {a b : ℕ} {U : Finset ℕ}
    (hU : U ⊆ Finset.Icc a b) (haU : a ∈ U) (f : Finset ℕ → M) :
    (∑ S ∈ U.nonconsecutiveSubsets, f S) =
      (∑ S ∈ (U.erase a).nonconsecutiveSubsets, f S) +
      (∑ S' ∈ (U.filter (fun x ↦ a + 2 ≤ x)).nonconsecutiveSubsets, f (insert a S')) := by
  have hpart : (U.nonconsecutiveSubsets.filter (fun S ↦ a ∉ S)) ∪
      (U.nonconsecutiveSubsets.filter (fun S ↦ a ∈ S)) = U.nonconsecutiveSubsets :=
    (Finset.union_comm _ _).trans
      (Finset.filter_union_filter_not_eq (fun S ↦ a ∈ S) U.nonconsecutiveSubsets)
  have hdisj : Disjoint (U.nonconsecutiveSubsets.filter (fun S ↦ a ∉ S))
      (U.nonconsecutiveSubsets.filter (fun S ↦ a ∈ S)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  rw [← hpart, Finset.sum_union hdisj]
  congr 1
  · have h1 : U.nonconsecutiveSubsets.filter (fun S ↦ a ∉ S) =
        (U.erase a).nonconsecutiveSubsets := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_nonconsecutiveSubsets_iff, Finset.subset_erase]
      tauto
    rw [h1]
  · symm
    refine Finset.sum_bij (fun S' _ ↦ insert a S')
      (fun S' hS' ↦ ?_)
      (fun S₁' hS₁' S₂' hS₂' heq ↦ ?_)
      (fun S hS ↦ ?_)
      (fun _ _ ↦ rfl)
    · obtain ⟨hS'_sub, hS'_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS'
      refine Finset.mem_filter.mpr ⟨Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨fun x hx ↦ ?_, ?_⟩,
        Finset.mem_insert_self a S'⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haU
        · exact (Finset.mem_filter.mp (hS'_sub hx')).1
      · rw [Finset.isNonconsecutive_insert_iff]
        refine ⟨hS'_nc, fun ha1 ↦ ?_, fun x hx _ ↦ ?_⟩
        · have := (Finset.mem_filter.mp (hS'_sub ha1)).2; omega
        · have := (Finset.mem_Icc.mp (hU (Finset.mem_filter.mp (hS'_sub hx)).1)).1; omega
    · obtain ⟨h1, _⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₁'
      obtain ⟨h2, _⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₂'
      have ha1 : a ∉ S₁' := fun h ↦ by have := (Finset.mem_filter.mp (h1 h)).2; omega
      have ha2 : a ∉ S₂' := fun h ↦ by have := (Finset.mem_filter.mp (h2 h)).2; omega
      rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, heq]
    · obtain ⟨hS_nc_mem, haS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hS_sub, hS_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS_nc_mem
      refine ⟨S.erase a, Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨fun x hx ↦ ?_,
        hS_nc.subset (Finset.erase_subset _ _)⟩, Finset.insert_erase haS⟩
      obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp hx
      have hxU := hS_sub hxS
      have hxa_ge := (Finset.mem_Icc.mp (hU hxU)).1
      have ha1 : a + 1 ≠ x := fun h ↦ (Finset.isNonconsecutive_def S).mp hS_nc a haS (h ▸ hxS)
      exact Finset.mem_filter.mpr ⟨hxU, by omega⟩

/-- Left-edge block alternating sum: for $1 \le b \le r$,
$\sum_{S \in \mathrm{NC}([2, b])} (-1)^{|S|} \wp_q(\alpha_{[1, b] \setminus S}) = X^b$. -/
theorem sum_nonconsec_left_edge {r b : ℕ} (hb1 : 1 ≤ b) (hbr : b ≤ r) :
    (∑ S ∈ (Finset.Icc 2 b).nonconsecutiveSubsets,
      (-1 : ℤ) ^ S.card • slWPQ r (alphaSubset r (Finset.Icc 1 b \ S))) =
      (Polynomial.X : Polynomial ℤ) ^ b := by
  rcases eq_or_lt_of_le hb1 with rfl | hb2
  · have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp, Finset.nonconsecutiveSubsets_empty, Finset.sum_singleton]
    simp [slWPQ_alphaSimple le_rfl hbr]
  · rw [sum_nonconsec_split_max le_rfl (Finset.mem_Icc.mpr ⟨hb2, le_rfl⟩)]
    have her : (Finset.Icc 2 b).erase b = Finset.Icc (1 + 1) (b - 1) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hflt : (Finset.Icc 2 b).filter (fun x ↦ x + 2 ≤ b) = Finset.Icc (1 + 1) (b - 1 - 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [her, hflt, sum_nonconsec_interior_interval_eq_slQMult_zero le_rfl hb1 hbr]
    have h2 : (∑ S' ∈ (Finset.Icc (1 + 1) (b - 1 - 1)).nonconsecutiveSubsets,
        (-1 : ℤ) ^ (insert b S').card • slWPQ r (alphaSubset r (Finset.Icc 1 b \ insert b S'))) =
        -(∑ S' ∈ (Finset.Icc (1 + 1) (b - 1 - 1)).nonconsecutiveSubsets,
          (-1 : ℤ) ^ S'.card • slWPQ r (alphaSubset r (Finset.Icc 1 (b - 1) \ S'))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S' hS' ↦ ?_
      have hS'_sub := (Finset.mem_nonconsecutiveSubsets_iff.mp hS').1
      have hb_not : b ∉ S' := fun h ↦ by have := Finset.mem_Icc.mp (hS'_sub h); omega
      have hsdiff : Finset.Icc 1 b \ insert b S' = Finset.Icc 1 (b - 1) \ S' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
        exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨h1, by have : x ≠ b := fun h ↦ hn (Or.inl h); omega⟩,
            fun hS ↦ hn (Or.inr hS)⟩,
          fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨h1, by omega⟩, fun h ↦ h.elim (by omega) hn⟩⟩
      rw [Finset.card_insert_of_notMem hb_not, pow_succ, mul_neg, mul_one, neg_smul, hsdiff]
    rw [h2, sum_nonconsec_interior_interval_eq_slQMult_zero le_rfl (by omega) (by omega)]
    have hb_top : b - 1 + 1 = b := by omega
    have hb_prev : b - 1 - 1 + 1 = b - 1 := by omega
    rw [hb_top, hb_prev]
    conv_lhs => rw [show b = (b - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      show b - 1 + 1 = b by omega]
    ring

/-- Right-edge block alternating sum: for $1 \le a \le r$,
$\sum_{S \in \mathrm{NC}([a, r - 1])} (-1)^{|S|} \wp_q(\alpha_{[a, r] \setminus S})
  = X^{r - a + 1}$. -/
theorem sum_nonconsec_right_edge {r a : ℕ} (ha1 : 1 ≤ a) (har : a ≤ r) :
    (∑ S ∈ (Finset.Icc a (r - 1)).nonconsecutiveSubsets,
      (-1 : ℤ) ^ S.card • slWPQ r (alphaSubset r (Finset.Icc a r \ S))) =
      (Polynomial.X : Polynomial ℤ) ^ (r - a + 1) := by
  rcases eq_or_lt_of_le har with har_eq | hlt
  · subst a
    have hemp : Finset.Icc r (r - 1) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have := Finset.mem_Icc.mp hx; omega
    rw [hemp, Finset.nonconsecutiveSubsets_empty, Finset.sum_singleton]
    simp [slWPQ_alphaSimple ha1 le_rfl]
  · rw [sum_nonconsec_split_min le_rfl (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    have her : (Finset.Icc a (r - 1)).erase a = Finset.Icc (a + 1) (r - 1) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hflt : (Finset.Icc a (r - 1)).filter (fun x ↦ a + 2 ≤ x) =
        Finset.Icc (a + 1 + 1) (r - 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [her, hflt, sum_nonconsec_interior_interval_eq_slQMult_zero ha1 har le_rfl]
    have h2 : (∑ S' ∈ (Finset.Icc (a + 1 + 1) (r - 1)).nonconsecutiveSubsets,
        (-1 : ℤ) ^ (insert a S').card • slWPQ r (alphaSubset r (Finset.Icc a r \ insert a S'))) =
        -(∑ S' ∈ (Finset.Icc (a + 1 + 1) (r - 1)).nonconsecutiveSubsets,
          (-1 : ℤ) ^ S'.card • slWPQ r (alphaSubset r (Finset.Icc (a + 1) r \ S'))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S' hS' ↦ ?_
      have hS'_sub := (Finset.mem_nonconsecutiveSubsets_iff.mp hS').1
      have ha_not : a ∉ S' := fun h ↦ by have := Finset.mem_Icc.mp (hS'_sub h); omega
      have hsdiff : Finset.Icc a r \ insert a S' = Finset.Icc (a + 1) r \ S' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
        exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨by have : x ≠ a := fun h ↦ hn (Or.inl h); omega, h2⟩,
            fun hS ↦ hn (Or.inr hS)⟩,
          fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨by omega, h2⟩, fun h ↦ h.elim (by omega) hn⟩⟩
      rw [Finset.card_insert_of_notMem ha_not, pow_succ, mul_neg, mul_one, neg_smul, hsdiff]
    rw [h2, sum_nonconsec_interior_interval_eq_slQMult_zero (by omega) (by omega) le_rfl]
    have hprev : r - (a + 1) + 1 = r - a := by omega
    rw [hprev]
    conv_lhs => rw [show r - a + 1 = (r - a) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Multiplicative factorization of sums over `(U₁ ∪ U₂).nonconsecutiveSubsets` for separated
sets `U₁, U₂`. -/
theorem sum_nonconsec_union_mul {R : Type*} [CommRing R] {U₁ U₂ : Finset ℕ}
    (hsep : ∀ a ∈ U₁, ∀ b ∈ U₂, a + 1 < b) (f f₁ f₂ : Finset ℕ → R)
    (hmul : ∀ S₁ ∈ U₁.nonconsecutiveSubsets, ∀ S₂ ∈ U₂.nonconsecutiveSubsets,
      f (S₁ ∪ S₂) = f₁ S₁ * f₂ S₂) :
    (∑ S ∈ (U₁ ∪ U₂).nonconsecutiveSubsets, f S) =
      (∑ S₁ ∈ U₁.nonconsecutiveSubsets, f₁ S₁) *
      (∑ S₂ ∈ U₂.nonconsecutiveSubsets, f₂ S₂) := by
  have hdisj_U : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    absurd (hsep x hx1 x hx2) (by omega)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2)
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun S hS ↦ ?_)
    (fun p hp ↦ ?_)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hs1, hnc1⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hp1
    obtain ⟨hs2, hnc2⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hp2
    exact Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨Finset.union_subset_union hs1 hs2,
      Finset.isNonconsecutive_union_of_separated hnc1 hnc2
        (fun a ha b hb ↦ hsep a (hs1 ha) b (hs2 hb))⟩
  · obtain ⟨hp1_1, hp1_2⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hp2_1, hp2_2⟩ := Finset.mem_product.mp hp₂
    have hs1_1 := (Finset.mem_nonconsecutiveSubsets_iff.mp hp1_1).1
    have hs1_2 := (Finset.mem_nonconsecutiveSubsets_iff.mp hp1_2).1
    have hs2_1 := (Finset.mem_nonconsecutiveSubsets_iff.mp hp2_1).1
    have hs2_2 := (Finset.mem_nonconsecutiveSubsets_iff.mp hp2_2).1
    have hinter1 : ∀ {A B : Finset ℕ}, A ⊆ U₁ → B ⊆ U₂ → (A ∪ B) ∩ U₁ = A := by
      intro A B hA hB; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxU₁⟩ ↦ hx.elim id fun hxB ↦
          absurd hxU₁ (Finset.disjoint_right.mp hdisj_U (hB hxB)),
        fun hxA ↦ ⟨Or.inl hxA, hA hxA⟩⟩
    have hinter2 : ∀ {A B : Finset ℕ}, A ⊆ U₁ → B ⊆ U₂ → (A ∪ B) ∩ U₂ = B := by
      intro A B hA hB; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxU₂⟩ ↦ hx.elim
          (fun hxA ↦ absurd hxU₂ (Finset.disjoint_left.mp hdisj_U (hA hxA))) id,
        fun hxB ↦ ⟨Or.inr hxB, hB hxB⟩⟩
    exact Prod.ext
      ((hinter1 hs1_1 hs1_2).symm.trans ((congrArg (· ∩ U₁) heq).trans (hinter1 hs2_1 hs2_2)))
      ((hinter2 hs1_1 hs1_2).symm.trans ((congrArg (· ∩ U₂) heq).trans (hinter2 hs2_1 hs2_2)))
  · obtain ⟨hS_sub, hS_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS
    refine ⟨(S ∩ U₁, S ∩ U₂), Finset.mem_product.mpr
      ⟨Finset.mem_nonconsecutiveSubsets_iff.mpr
        ⟨Finset.inter_subset_right, hS_nc.subset Finset.inter_subset_left⟩,
       Finset.mem_nonconsecutiveSubsets_iff.mpr
        ⟨Finset.inter_subset_right, hS_nc.subset Finset.inter_subset_left⟩⟩, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1),
      fun hxS ↦ (Finset.mem_union.mp (hS_sub hxS)).elim
        (fun h1 ↦ Or.inl ⟨hxS, h1⟩) (fun h2 ↦ Or.inr ⟨hxS, h2⟩)⟩
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    exact (hmul p.1 hp1 p.2 hp2).symm

/-- For $1 \le i \le j \le r$, the $q$-multiplicity of the positive root $\alpha_{i,j}$ in the
adjoint representation of $\mathfrak{sl}_{r+1}(\mathbb{C})$ is
$m_q(\tilde{\alpha}_r, \alpha_{i,j}) = X^{r - j + i - 1}$. -/
theorem slQMult_alphaInterval {r i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    slQMult r (slHighestRoot r) (alphaInterval r i j) =
      (Polynomial.X : Polynomial ℤ) ^ (r - j + i - 1) := by
  have hsub : Finset.Icc i j ⊆ Finset.Icc 1 r :=
    fun x hx ↦ Finset.mem_Icc.mpr ⟨le_trans hi (Finset.mem_Icc.mp hx).1,
      le_trans (Finset.mem_Icc.mp hx).2 hj⟩
  rw [← alphaSubset_Icc, slQMult_alphaSubset_eq_sum_nonconsecutive hsub]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rcases eq_or_lt_of_le hj with hj_eq | hjr
    · subst j
      have hemp : Finset.Icc 2 (r - 1) \ Finset.Icc 1 r = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
          have h2 := (Finset.mem_sdiff.mp hx).2
          exact h2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hemp, Finset.nonconsecutiveSubsets_empty, Finset.sum_singleton]
      simp
    · have hsdiff_U : Finset.Icc 2 (r - 1) \ Finset.Icc 1 j = Finset.Icc (j + 1) (r - 1) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [hsdiff_U]
      have hcongr : ∀ S ∈ (Finset.Icc (j + 1) (r - 1)).nonconsecutiveSubsets,
          Finset.Icc 1 r \ (Finset.Icc 1 j ∪ S) = Finset.Icc (j + 1) r \ S := by
        intro S _; ext x
        by_cases hxS : x ∈ S <;> simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union,
          hxS, or_true, or_false, not_true_eq_false, not_false_eq_true, and_false, and_true]
        omega
      rw [Finset.sum_congr rfl fun S hS ↦ by rw [hcongr S hS],
        sum_nonconsec_right_edge (by omega) (by omega)]
      congr 1; omega
  · rcases eq_or_lt_of_le hj with hj_eq | hjr
    · subst j
      have hsdiff_U : Finset.Icc 2 (r - 1) \ Finset.Icc i r = Finset.Icc 2 (i - 1) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [hsdiff_U]
      have hcongr : ∀ S ∈ (Finset.Icc 2 (i - 1)).nonconsecutiveSubsets,
          Finset.Icc 1 r \ (Finset.Icc i r ∪ S) = Finset.Icc 1 (i - 1) \ S := by
        intro S _; ext x
        by_cases hxS : x ∈ S <;> simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union,
          hxS, or_true, or_false, not_true_eq_false, not_false_eq_true, and_false, and_true]
        omega
      rw [Finset.sum_congr rfl fun S hS ↦ by rw [hcongr S hS],
        sum_nonconsec_left_edge (by omega) (by omega)]
      congr 1; omega
    · have hsdiff_U : Finset.Icc 2 (r - 1) \ Finset.Icc i j =
          Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union]; omega
      have hsep_U : ∀ a ∈ Finset.Icc 2 (i - 1), ∀ b ∈ Finset.Icc (j + 1) (r - 1), a + 1 < b := by
        intro a ha b hb
        have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).1; omega
      rw [hsdiff_U, sum_nonconsec_union_mul hsep_U _
        (fun S₁ ↦ (-1 : ℤ) ^ S₁.card • slWPQ r (alphaSubset r (Finset.Icc 1 (i - 1) \ S₁)))
        (fun S₂ ↦ (-1 : ℤ) ^ S₂.card • slWPQ r (alphaSubset r (Finset.Icc (j + 1) r \ S₂)))
        (fun S₁ hS₁ S₂ hS₂ ↦ ?_)]
      · rw [sum_nonconsec_left_edge (by omega) (by omega),
          sum_nonconsec_right_edge (by omega) (by omega), ← pow_add]
        congr 1; omega
      · have hS₁_sub := (Finset.mem_nonconsecutiveSubsets_iff.mp hS₁).1
        have hS₂_sub := (Finset.mem_nonconsecutiveSubsets_iff.mp hS₂).1
        have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          absurd (hsep_U x (hS₁_sub hx1) x (hS₂_sub hx2)) (by omega)
        have hsplit_set : Finset.Icc 1 r \ (Finset.Icc i j ∪ (S₁ ∪ S₂)) =
            (Finset.Icc 1 (i - 1) \ S₁) ∪ (Finset.Icc (j + 1) r \ S₂) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union]
          constructor
          · rintro ⟨⟨hx1, hxr⟩, hn⟩
            have hnij : ¬ (i ≤ x ∧ x ≤ j) := fun h ↦ hn (Or.inl h)
            have hn1 : x ∉ S₁ := fun h ↦ hn (Or.inr (Or.inl h))
            have hn2 : x ∉ S₂ := fun h ↦ hn (Or.inr (Or.inr h))
            by_cases hxi : x < i
            · exact Or.inl ⟨⟨hx1, by omega⟩, hn1⟩
            · exact Or.inr ⟨⟨by omega, hxr⟩, hn2⟩
          · rintro (⟨⟨hx1, hxi⟩, hn1⟩ | ⟨⟨hxj, hxr⟩, hn2⟩)
            · refine ⟨⟨hx1, by omega⟩, fun h ↦ ?_⟩
              rcases h with ⟨_, _⟩ | (h1 | h2)
              · omega
              · exact hn1 h1
              · have := Finset.mem_Icc.mp (hS₂_sub h2); omega
            · refine ⟨⟨by omega, hxr⟩, fun h ↦ ?_⟩
              rcases h with ⟨_, _⟩ | (h1 | h2)
              · omega
              · have := Finset.mem_Icc.mp (hS₁_sub h1); omega
              · exact hn2 h2
        have hsubL : Finset.Icc 1 (i - 1) \ S₁ ⊆ Finset.Icc 1 r := fun x hx ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1,
            by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2; omega⟩
        have hsubR : Finset.Icc (j + 1) r \ S₂ ⊆ Finset.Icc 1 r := fun x hx ↦
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1; omega,
            (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2⟩
        have hsepLR : ∀ a ∈ Finset.Icc 1 (i - 1) \ S₁,
            ∀ b ∈ Finset.Icc (j + 1) r \ S₂, a + 1 < b := by
          intro a ha b hb
          have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).2
          have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hb).1).1
          omega
        rw [Finset.card_union_of_disjoint hdisj12, pow_add, hsplit_set,
          slWPQ_alphaSubset_union_of_separated hsubL hsubR hsepLR,
          zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
        ring

/-! ### Section 3: Middle-gap $A, B, C, D$ partition and Theorem 1.4 (`thm: difference of q's`) -/

/-- Middle-gap block alternating sum over nonconsecutive subsets via the four-set endpoint
partition: for $1 \le a \le b \le r$,
\[
  \sum_{S \in \mathrm{NC}([a, b])} (-1)^{|S|} \wp_q(\alpha_{[a, b] \setminus S})
    = X^{b - a + 1} - X^{b - a}.
\] -/
theorem sum_nonconsec_middle_gap {r a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    (∑ S ∈ (Finset.Icc a b).nonconsecutiveSubsets,
      (-1 : ℤ) ^ S.card • slWPQ r (alphaSubset r (Finset.Icc a b \ S))) =
      (Polynomial.X : Polynomial ℤ) ^ (b - a + 1) - Polynomial.X ^ (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt1
  · -- Case `j = 1` (`b = a`, lines 421–432): `NC([a, a]) = {∅, {a}}`
    simp only [Finset.Icc_self, Finset.nonconsecutiveSubsets_singleton]
    have hne : (∅ : Finset ℕ) ≠ {a} := (Finset.singleton_ne_empty a).symm
    rw [Finset.sum_pair hne]
    simp only [Finset.card_empty, pow_zero, one_smul, Finset.sdiff_empty, alphaSubset_singleton,
      slWPQ_alphaSimple ha hb, Finset.card_singleton, pow_one, neg_smul, Finset.sdiff_self,
      alphaSubset_empty, slWPQ_zero, Nat.sub_self]
    ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt1) with hba1 | hlt2
    · -- Case `j = 2` (`b = a + 1`, lines 433–445): `NC([a, a + 1]) = {∅, {a}, {a + 1}}`
      subst b
      have har : a ≤ r := by omega
      rw [sum_nonconsec_split_min le_rfl (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
      have her1 : (Finset.Icc a (a + 1)).erase a = {a + 1} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hflt1 : (Finset.Icc a (a + 1)).filter (fun x ↦ a + 2 ≤ x) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hx
          have := Finset.mem_Icc.mp h1
          omega
      rw [her1, hflt1, Finset.nonconsecutiveSubsets_singleton, Finset.nonconsecutiveSubsets_empty,
        Finset.sum_pair (Finset.singleton_ne_empty (a + 1)).symm, Finset.sum_singleton]
      have hs1 : Finset.Icc a (a + 1) \ {a + 1} = {a} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hs2 : Finset.Icc a (a + 1) \ insert a ∅ = {a + 1} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
          Finset.notMem_empty, or_false, Finset.mem_singleton]; omega
      simp only [Finset.card_empty, pow_zero, one_smul, Finset.sdiff_empty, hs1, hs2,
        alphaSubset_Icc, alphaSubset_singleton, slWPQ_alphaInterval_eq ha (by omega) hb,
        slWPQ_alphaSimple ha har, slWPQ_alphaSimple (by omega : 1 ≤ a + 1) hb,
        Finset.card_singleton, Finset.notMem_empty, not_false_eq_true, Finset.card_insert_of_notMem,
        pow_one, neg_smul, show a + 1 - a = 1 by omega]
      ring
    · -- Case `j ≥ 3` (`a + 2 ≤ b`, lines 447–691): partition into `A, B, C, D` by endpoints
      have hab2 : a + 2 ≤ b := hlt2
      rw [sum_nonconsec_split_min le_rfl (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)]
      have her_a : (Finset.Icc a b).erase a = Finset.Icc (a + 1) b := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      have hflt_a : (Finset.Icc a b).filter (fun x ↦ a + 2 ≤ x) = Finset.Icc (a + 2) b := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [her_a, hflt_a,
        sum_nonconsec_split_max le_rfl (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
        sum_nonconsec_split_max le_rfl (Finset.mem_Icc.mpr ⟨hab2, le_rfl⟩)]
      have hA_dom : (Finset.Icc (a + 1) b).erase b = Finset.Icc (a + 1) (b - 1) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      have hC_dom : (Finset.Icc (a + 1) b).filter (fun x ↦ x + 2 ≤ b) =
          Finset.Icc (a + 1) (b - 1 - 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hB_dom : (Finset.Icc (a + 2) b).erase b = Finset.Icc (a + 1 + 1) (b - 1) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      have hD_dom : (Finset.Icc (a + 2) b).filter (fun x ↦ x + 2 ≤ b) =
          Finset.Icc (a + 1 + 1) (b - 1 - 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hA_dom, hC_dom, hB_dom, hD_dom]
      have hA := sum_nonconsec_interior_interval_eq_slQMult_zero ha hab hb
      have hC : (∑ S' ∈ (Finset.Icc (a + 1) (b - 1 - 1)).nonconsecutiveSubsets,
          (-1 : ℤ) ^ (insert b S').card • slWPQ r (alphaSubset r (Finset.Icc a b \ insert b S'))) =
          -(∑ t ∈ Finset.Icc 1 (b - a), (Polynomial.X : Polynomial ℤ) ^ t) := by
        rw [show b - a = (b - 1) - a + 1 by omega,
          ← sum_nonconsec_interior_interval_eq_slQMult_zero (r := r) ha (by omega) (by omega),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S' hS' ↦ ?_
        have hS'_sub := (Finset.mem_nonconsecutiveSubsets_iff.mp hS').1
        have hb_not : b ∉ S' := fun h ↦ by have := Finset.mem_Icc.mp (hS'_sub h); omega
        have hsdiff : Finset.Icc a b \ insert b S' = Finset.Icc a (b - 1) \ S' := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
          exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨h1, by have : x ≠ b := fun h ↦ hn (Or.inl h); omega⟩,
              fun hS ↦ hn (Or.inr hS)⟩,
            fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨h1, by omega⟩, fun h ↦ h.elim (by omega) hn⟩⟩
        rw [Finset.card_insert_of_notMem hb_not, pow_succ, mul_neg, mul_one, neg_smul, hsdiff]
      have hB : (∑ S' ∈ (Finset.Icc (a + 1 + 1) (b - 1)).nonconsecutiveSubsets,
          (-1 : ℤ) ^ (insert a S').card • slWPQ r (alphaSubset r (Finset.Icc a b \ insert a S'))) =
          -(∑ t ∈ Finset.Icc 1 (b - a), (Polynomial.X : Polynomial ℤ) ^ t) := by
        rw [show b - a = b - (a + 1) + 1 by omega,
          ← sum_nonconsec_interior_interval_eq_slQMult_zero (r := r) (by omega) (by omega) hb,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S' hS' ↦ ?_
        have hS'_sub := (Finset.mem_nonconsecutiveSubsets_iff.mp hS').1
        have ha_not : a ∉ S' := fun h ↦ by have := Finset.mem_Icc.mp (hS'_sub h); omega
        have hsdiff : Finset.Icc a b \ insert a S' = Finset.Icc (a + 1) b \ S' := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
          exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨by have : x ≠ a := fun h ↦ hn (Or.inl h); omega, h2⟩,
              fun hS ↦ hn (Or.inr hS)⟩,
            fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨by omega, h2⟩, fun h ↦ h.elim (by omega) hn⟩⟩
        rw [Finset.card_insert_of_notMem ha_not, pow_succ, mul_neg, mul_one, neg_smul, hsdiff]
      have hD : (∑ S' ∈ (Finset.Icc (a + 1 + 1) (b - 1 - 1)).nonconsecutiveSubsets,
          (-1 : ℤ) ^ (insert a (insert b S')).card •
            slWPQ r (alphaSubset r (Finset.Icc a b \ insert a (insert b S')))) =
          ∑ t ∈ Finset.Icc 1 (b - a - 1), (Polynomial.X : Polynomial ℤ) ^ t := by
        rw [show b - a - 1 = (b - 1) - (a + 1) + 1 by omega,
          ← sum_nonconsec_interior_interval_eq_slQMult_zero (r := r)
            (by omega) (by omega) (by omega)]
        refine Finset.sum_congr rfl fun S' hS' ↦ ?_
        have hS'_sub := (Finset.mem_nonconsecutiveSubsets_iff.mp hS').1
        have hb_not : b ∉ S' := fun h ↦ by have := Finset.mem_Icc.mp (hS'_sub h); omega
        have ha_not : a ∉ insert b S' := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨by omega, fun h ↦ by have := Finset.mem_Icc.mp (hS'_sub h); omega⟩
        have hsdiff : Finset.Icc a b \ insert a (insert b S') =
            Finset.Icc (a + 1) (b - 1) \ S' := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro ⟨⟨h1, h2⟩, hn⟩
            have hxa : x ≠ a := fun h ↦ hn (Or.inl h)
            have hxb : x ≠ b := fun h ↦ hn (Or.inr (Or.inl h))
            exact ⟨⟨by omega, by omega⟩, fun hS ↦ hn (Or.inr (Or.inr hS))⟩
          · rintro ⟨⟨h1, h2⟩, hn⟩
            refine ⟨⟨by omega, by omega⟩, fun h ↦ ?_⟩
            rcases h with rfl | rfl | hS
            · omega
            · omega
            · exact hn hS
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
          show S'.card + 1 + 1 = S'.card + 2 by omega, pow_add, show (-1 : ℤ) ^ 2 = 1 by decide,
          mul_one, hsdiff]
      rw [hA, hC, hB, hD]
      have hsum1 : ∑ t ∈ Finset.Icc 1 (b - a), (Polynomial.X : Polynomial ℤ) ^ t =
          (∑ t ∈ Finset.Icc 1 (b - a - 1), Polynomial.X ^ t) + Polynomial.X ^ (b - a) := by
        conv_lhs => rw [show b - a = (b - a - 1) + 1 by omega]
        rw [Finset.sum_Icc_succ_top (by omega), show b - a - 1 + 1 = b - a by omega]
      have hsum2 : ∑ t ∈ Finset.Icc 1 (b - a + 1), (Polynomial.X : Polynomial ℤ) ^ t =
          (∑ t ∈ Finset.Icc 1 (b - a - 1), Polynomial.X ^ t) + Polynomial.X ^ (b - a) +
            Polynomial.X ^ (b - a + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega), hsum1]
      rw [hsum2, hsum1]
      ring

/-- For $1 \le i \le r - 2$ and $1 \le j \le r - i - 1$, the $q$-multiplicity of the sum
$\alpha_{1,i} + \alpha_{i+j+1,r}$ of two separated outer positive roots is
\[
  m_q(\tilde{\alpha}_r, \alpha_{1,i} + \alpha_{i+j+1,r}) = X^j - X^{j-1}.
\] -/
theorem slQMult_sum_two_outer_intervals {r i j : ℕ}
    (hi1 : 1 ≤ i) (hir : i ≤ r - 2) (hj1 : 1 ≤ j) (hjr : j ≤ r - i - 1) :
    slQMult r (slHighestRoot r) (alphaInterval r 1 i + alphaInterval r (i + j + 1) r) =
      (Polynomial.X : Polynomial ℤ) ^ j - Polynomial.X ^ (j - 1) := by
  have hir_use : i ≤ r - 2 := hir
  have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + j + 1) r) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have := Finset.mem_Icc.mp hx1; have := Finset.mem_Icc.mp hx2; omega
  have hsub : Finset.Icc 1 i ∪ Finset.Icc (i + j + 1) r ⊆ Finset.Icc 1 r := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · have := Finset.mem_Icc.mp h1; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := Finset.mem_Icc.mp h2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← alphaSubset_Icc, ← alphaSubset_Icc, ← alphaSubset_union hdisj,
    slQMult_alphaSubset_eq_sum_nonconsecutive hsub]
  have hsdiff_U : Finset.Icc 2 (r - 1) \ (Finset.Icc 1 i ∪ Finset.Icc (i + j + 1) r) =
      Finset.Icc (i + 1) (i + j) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsdiff_U]
  have hcongr : ∀ S ∈ (Finset.Icc (i + 1) (i + j)).nonconsecutiveSubsets,
      Finset.Icc 1 r \ ((Finset.Icc 1 i ∪ Finset.Icc (i + j + 1) r) ∪ S) =
        Finset.Icc (i + 1) (i + j) \ S := by
    intro S _; ext x
    by_cases hxS : x ∈ S <;> simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union,
      hxS, or_true, or_false, not_true_eq_false, not_false_eq_true, and_false, and_true]
    omega
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [hcongr S hS],
    sum_nonconsec_middle_gap (by omega) (by omega) (by omega)]
  have h1 : i + j - (i + 1) + 1 = j := by omega
  have h2 : i + j - (i + 1) = j - 1 := by omega
  rw [h1, h2]

end Papers.arxiv_2603_20053
