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

public import Papers.arxiv_2603_20053.WeylAlternation

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Partition Polynomial Factorization and Shift-Rank Invariance

Formalization of Lemmas 3.1 and 3.2 in Section 3 of Matt
McClinton, *"On the $q$-multiplicity of sums of distinct simple roots of
$\mathfrak{sl}_{r+1}(\mathbb{C})$"* (`arXiv:2603.20053v1`):

* **Lemma 3.1 (`\label{lemma: rescaling q partition is cool}`, citing Harry Lemma 3.4)**:
  `slWPQ_alphaInterval_eq` and `slWPQ_alphaInterval_eq_shift` prove
  $\wp_q(\alpha_{i,j}) = \wp_q(\alpha_{1,j-i+1}) = X(X+1)^{j-i}$ for $1 \le i \le j \le r$.
* **Lemma 3.2**:
  `slWPQ_alphaSubset_eq_prod` proves $\wp_q(\alpha_I) = \prod_{x=1}^{n(I)} \wp_q(\alpha_{i_x,j_x})$
  across the canonical interval partition of any $I \subseteq [1, r]$, implying closed-form
  interval-product evaluation (`slWPQ_alphaSubset_eq_intervalProd`) and shift-rank invariance
  (`slWPQ_alphaSubset_shift_rank`).

## Source correspondence

Corresponds to Section 3, lines 370–402 of
`weightmultpaper.tex` (`arXiv:2603.20053v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_20053

open TauCeti LieAlgebra LieAlgebra.SpecialLinear RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Positive-root coordinates and Lemma 3.1: $\wp_q(\alpha_{i,j}) = X(X+1)^{j-i}$ -/

private lemma exists_unique_pair_of_posRoot {r : ℕ} {γ : (slCartan r).root}
    (hγ : γ ∈ posRootsFinset (slRootSystem r) (slBase r)) :
    ∃ a b : ℕ, ∃ (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r),
      γ = posRootIdxIcc r a b ha hab hb := by
  obtain ⟨a, b, ha, hab, hb, hroot⟩ := exists_Icc_of_mem_posRootsFinset hγ
  refine ⟨a, b, ha, hab, hb, ?_⟩
  apply (slRootSystem r).root.injective
  rw [hroot, root_posRootIdxIcc]

private noncomputable def posRootsContaining (r k : ℕ) : Finset (slCartan r).root :=
  let _ := Classical.propDecidable
  (posRootsFinset (slRootSystem r) (slBase r)).filter
    (fun γ ↦ ∃ a b : ℕ, ∃ (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r),
      γ = posRootIdxIcc r a b ha hab hb ∧ k ∈ Finset.Icc a b)

private lemma mem_posRootsContaining_iff {r k : ℕ} {γ : (slCartan r).root} :
    γ ∈ posRootsContaining r k ↔
      γ ∈ posRootsFinset (slRootSystem r) (slBase r) ∧
        ∃ a b : ℕ, ∃ (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r),
          γ = posRootIdxIcc r a b ha hab hb ∧ k ∈ Finset.Icc a b := by
  let _ := Classical.propDecidable
  exact Finset.mem_filter

private lemma sum_nsmul_icc_eq_sum_indicator {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Finset ι) (fa fb : ι → ℕ) (c : ι → ℕ) (v : ℕ → M) (r : ℕ)
    (hfa : ∀ γ ∈ s, 1 ≤ fa γ) (hfab : ∀ γ ∈ s, fa γ ≤ fb γ) (hfb : ∀ γ ∈ s, fb γ ≤ r)
    (w : ι → M) (hw : ∀ γ ∈ s, w γ = ∑ m ∈ Finset.Icc (fa γ) (fb γ), v m) :
    (∑ γ ∈ s, c γ • w γ) =
      ∑ m ∈ Finset.Icc 1 r,
        ((∑ γ ∈ s, if m ∈ Finset.Icc (fa γ) (fb γ) then c γ else 0 : ℕ) : ℂ) • v m := by
  have hterm : ∀ γ ∈ s, c γ • w γ =
      ∑ m ∈ Finset.Icc 1 r,
        ((if m ∈ Finset.Icc (fa γ) (fb γ) then c γ else 0 : ℕ) : ℂ) • v m := by
    intro γ hγ
    rw [hw γ hγ, Finset.smul_sum]
    symm
    have hite : ∀ m ∈ Finset.Icc 1 r,
        ((if m ∈ Finset.Icc (fa γ) (fb γ) then c γ else 0 : ℕ) : ℂ) • v m =
          if m ∈ Finset.Icc (fa γ) (fb γ) then c γ • v m else 0 := by
      intro m _
      by_cases hm : m ∈ Finset.Icc (fa γ) (fb γ) <;> simp [hm, Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 r).filter (fun m ↦ m ∈ Finset.Icc (fa γ) (fb γ)) =
        Finset.Icc (fa γ) (fb γ) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hfa γ hγ; have := hfab γ hγ; have := hfb γ hγ; omega
    rw [hfilt]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.cast_sum, Finset.sum_smul]

private lemma sum_sub_smul_eq_zero_of_eq {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Finset ι) (dL dR : ι → ℕ) (v : ι → M) {x : M}
    (hL : x = ∑ m ∈ s, (dL m : ℂ) • v m) (hR : x = ∑ m ∈ s, (dR m : ℂ) • v m) :
    ∑ m ∈ s, ((dL m : ℂ) - (dR m : ℂ)) • v m = 0 := by
  simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
  exact hL.symm.trans hR

private lemma sum_zero_at_eq_of_single_add {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
    (s : Finset ι) (c : ι → ℕ) (v : ι → M) {a : ι} {t : M}
    (ha : a ∈ s) (hca : c a = 1) (hsum : (∑ x ∈ s, c x • v x) = t + v a) :
    (∑ x ∈ s, (if x = a then 0 else c x) • v x) = t := by
  have hsplit : (∑ x ∈ s, (if x = a then 0 else c x) • v x) + v a = ∑ x ∈ s, c x • v x := by
    have hsingle : v a = ∑ x ∈ s, (if x = a then 1 else 0) • v x := by
      rw [Finset.sum_eq_single_of_mem a ha (fun x _ hx ↦ by simp [hx])]
      simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← add_smul]
    congr 1
    by_cases hx : x = a
    · subst hx; simp [hca]
    · simp [hx]
  exact add_right_cancel (hsplit.trans hsum)

private lemma simpleRoot_coeff_of_isKostantPartition_subset {r : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 r) {c : (slCartan r).root → ℕ}
    (hc : IsKostantPartition (slRootSystem r) (slBase r) (alphaSubset r S) c) :
    ∀ k ∈ Finset.Icc 1 r,
      (∑ γ ∈ posRootsContaining r k, c γ) = if k ∈ S then 1 else 0 := by
  classical
  have hsum := ((isKostantPartition_iff (slRootSystem r) (slBase r) _ c).mp hc).2
  let P := posRootsFinset (slRootSystem r) (slBase r)
  have hex_pair : ∀ γ : (slCartan r).root,
      ∃ a b : ℕ, γ ∈ P → ∃ (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r),
        γ = posRootIdxIcc r a b ha hab hb := by
    intro γ
    by_cases hγ : γ ∈ P
    · obtain ⟨a, b, ha, hab, hb, heq⟩ := exists_unique_pair_of_posRoot hγ
      exact ⟨a, b, fun _ ↦ ⟨ha, hab, hb, heq⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hγ⟩
  choose fa fb hfab_spec using hex_pair
  let dL : ℕ → ℕ := fun m ↦ ∑ γ ∈ P, if m ∈ Finset.Icc (fa γ) (fb γ) then c γ else 0
  let dR : ℕ → ℕ := fun m ↦ if m ∈ S then 1 else 0
  have hexp_lhs : (∑ γ ∈ P, c γ • (slRootSystem r).root γ) =
      ∑ m ∈ Finset.Icc 1 r, (dL m : ℂ) • alphaSimple r m :=
    sum_nsmul_icc_eq_sum_indicator P fa fb c (alphaSimple r) r
      (fun γ hγ ↦ (hfab_spec γ hγ).choose)
      (fun γ hγ ↦ (hfab_spec γ hγ).choose_spec.choose)
      (fun γ hγ ↦ (hfab_spec γ hγ).choose_spec.choose_spec.choose)
      (slRootSystem r).root
      (fun γ hγ ↦ by
        obtain ⟨ha, hab, hb, heq⟩ := hfab_spec γ hγ
        exact ((congrArg (slRootSystem r).root heq).trans (root_posRootIdxIcc ha hab hb)).trans
          (alphaInterval_def r (fa γ) (fb γ)))
  have hexp_rhs : alphaSubset r S = ∑ m ∈ Finset.Icc 1 r, (dR m : ℂ) • alphaSimple r m :=
    alphaSubset_eq_sum_indicator hS dR (fun _ _ ↦ rfl)
  have hdiff : ∑ m ∈ Finset.Icc 1 r, ((dL m : ℂ) - (dR m : ℂ)) • alphaSimple r m = 0 :=
    sum_sub_smul_eq_zero_of_eq (Finset.Icc 1 r) dL dR (alphaSimple r)
      (hsum.symm.trans hexp_lhs) hexp_rhs
  intro k hk
  have hk_bounds := Finset.mem_Icc.mp hk
  have hck := coeff_eq_zero_of_sum_alphaSimple_eq_zero r _ hdiff hk_bounds.1 hk_bounds.2
  have hnat_eq : dL k = dR k := Nat.cast_injective (R := ℂ) (sub_eq_zero.mp hck)
  change (∑ γ ∈ posRootsContaining r k, c γ) = dR k
  rw [← hnat_eq]
  dsimp [dL]
  rw [← Finset.sum_filter]
  congr 1
  ext γ
  simp only [Finset.mem_filter, mem_posRootsContaining_iff, P]
  refine ⟨fun ⟨hγ, a, b', ha, hab, hb, hγ_ab, hk_ab⟩ ↦ ⟨hγ, ?_⟩,
    fun ⟨hγ, hk_in⟩ ↦ ?_⟩
  · obtain ⟨ha0, hab0, hb0, heq0⟩ := hfab_spec γ hγ
    have heq_ab := posRootIdxIcc_injective ha0 hab0 hb0 ha hab hb (heq0.symm.trans hγ_ab)
    rwa [heq_ab.1, heq_ab.2]
  · obtain ⟨ha0, hab0, hb0, heq0⟩ := hfab_spec γ hγ
    exact ⟨hγ, fa γ, fb γ, ha0, hab0, hb0, heq0, hk_in⟩

private lemma abstract_kostantQPartition_fiber_sum
    {ι R M N α : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [CharZero R] [Finite ι]
    (P : RootPairing ι R M N) (b : P.Base)
    (ν : M) (S : Finset α) (γ : α → ι) (w : α → M)
    (hγ : ∀ a ∈ S, γ a ∈ posRootsFinset P b)
    (hsplit : ∀ a ∈ S, w a + P.root (γ a) = ν)
    (huniq : ∀ c, IsKostantPartition P b ν c → ∃! a : α, a ∈ S ∧ c (γ a) = 1)
    (hnot_in_tail : ∀ a ∈ S, ∀ c', IsKostantPartition P b (w a) c' → c' (γ a) = 0) :
    kostantQPartition P b ν = Polynomial.X * ∑ a ∈ S, kostantQPartition P b (w a) := by
  let _ : DecidableEq ι := Classical.decEq _
  let _ : DecidableEq α := Classical.decEq _
  let AllKP := {c : ι → ℕ // IsKostantPartition P b ν c}
  let _ : Fintype AllKP := Fintype.ofFinite _
  have hmaps : ∀ c ∈ (Finset.univ : Finset AllKP), (huniq c.1 c.2).choose ∈ S :=
    fun c _ ↦ (huniq c.1 c.2).choose_spec.1.1
  rw [kostantQPartition_eq_sum]
  change (∑ c ∈ (Finset.univ : Finset AllKP),
    Polynomial.X ^ kostantPartitionPartCount P b c.1) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  let TailA := {c' : ι → ℕ // IsKostantPartition P b (w a) c'}
  let _ : Fintype TailA := Fintype.ofFinite _
  have hone_kp : IsKostantPartition P b (P.root (γ a)) (fun x ↦ if x = γ a then 1 else 0) := by
    refine (isKostantPartition_iff P b _ _).mpr ⟨fun x hx ↦ ?_, ?_⟩
    · have hxa : x = γ a := by_contra fun hne ↦
        (Function.mem_support.mp hx) (ite_eq_right hne)
      exact hxa ▸ (mem_posRootsFinset P b _).mp (hγ a ha)
    · rw [Finset.sum_eq_single_of_mem (γ a) (hγ a ha)
        (fun x _ hx ↦ by rw [ite_eq_right hx, zero_smul])]
      rw [ite_eq_left rfl, one_smul]
  have hadd_kp : ∀ c' : TailA,
      IsKostantPartition P b ν (c'.1 + fun x ↦ if x = γ a then 1 else 0) := by
    intro c'
    rw [← hsplit a ha]
    obtain ⟨hsupp1, hsum1⟩ := (isKostantPartition_iff P b _ c'.1).mp c'.2
    obtain ⟨hsupp2, hsum2⟩ := (isKostantPartition_iff P b _ _).mp hone_kp
    refine (isKostantPartition_iff P b _ _).mpr ⟨fun x hx ↦ ?_, ?_⟩
    · have hne : c'.1 x + (if x = γ a then 1 else 0) ≠ 0 := Function.mem_support.mp hx
      by_cases hc0 : c'.1 x = 0
      · exact hsupp2 (Function.mem_support.mpr (by omega))
      · exact hsupp1 (Function.mem_support.mpr hc0)
    · simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hsum1 hsum2
  rw [kostantQPartition_eq_sum, Finset.mul_sum]
  change _ = ∑ c' ∈ (Finset.univ : Finset TailA),
    Polynomial.X * Polynomial.X ^ kostantPartitionPartCount P b c'.1
  symm
  refine Finset.sum_bij
    (fun c' _ ↦ ⟨c'.1 + fun x ↦ if x = γ a then 1 else 0, hadd_kp c'⟩)
    (fun c' _ ↦ ?_)
    (fun c₁' _ c₂' _ heq ↦ ?_)
    (fun c hc_mem ↦ ?_)
    (fun c' _ ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    symm
    refine (huniq _ (hadd_kp c')).choose_spec.2 a ⟨ha, ?_⟩
    dsimp only [Pi.add_apply]
    rw [hnot_in_tail a ha c'.1 c'.2, ite_eq_left rfl]
  · apply Subtype.ext; funext x
    have hval := congrFun (congrArg Subtype.val heq) x
    dsimp only [Pi.add_apply] at hval
    omega
  · have hchoose_a : (huniq c.1 c.2).choose = a := (Finset.mem_filter.mp hc_mem).2
    have hc_γa : c.1 (γ a) = 1 := hchoose_a ▸ (huniq c.1 c.2).choose_spec.1.2
    have htail_kp : IsKostantPartition P b (w a)
        (fun x ↦ if x = γ a then 0 else c.1 x) := by
      refine (isKostantPartition_iff P b _ _).mpr ⟨fun x hx ↦ ?_, ?_⟩
      · by_cases hxa : x = γ a
        · exact absurd (ite_eq_left hxa) (Function.mem_support.mp hx)
        · exact ((isKostantPartition_iff P b _ c.1).mp c.2).1
            (Function.mem_support.mpr fun h0 ↦ (Function.mem_support.mp hx)
              ((ite_eq_right hxa).trans h0))
      · have hsum_c := ((isKostantPartition_iff P b _ c.1).mp c.2).2
        exact sum_zero_at_eq_of_single_add (posRootsFinset P b) c.1 P.root
          (hγ a ha) hc_γa (hsum_c.trans (hsplit a ha).symm)
    refine ⟨⟨_, htail_kp⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext; funext x
    dsimp only [Pi.add_apply]
    by_cases hxa : x = γ a
    · rw [ite_eq_left hxa, ite_eq_left hxa, zero_add, hxa, hc_γa]
    · rw [ite_eq_right hxa, ite_eq_right hxa, add_zero]
  · have hcnt : kostantPartitionPartCount P b
        (c'.1 + fun x ↦ if x = γ a then 1 else 0) =
        kostantPartitionPartCount P b c'.1 + 1 := by
      rw [kostantPartitionPartCount_add]
      congr 1
      rw [kostantPartitionPartCount_def, Finset.sum_eq_single_of_mem (γ a) (hγ a ha)
        (fun x _ hx ↦ ite_eq_right hx)]
      exact ite_eq_left rfl
    dsimp only
    rw [hcnt, pow_succ']

private noncomputable def intervalEndRoot (r j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ r) (a : ℕ) :
    (slCartan r).root :=
  if ha : 1 ≤ a ∧ a ≤ j then posRootIdxIcc r a j ha.1 ha.2 hj
  else posRootIdxIcc r 1 j le_rfl hj1 hj

private lemma intervalEndRoot_eq {r j a : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ r)
    (ha1 : 1 ≤ a) (haj : a ≤ j) :
    intervalEndRoot r j hj1 hj a = posRootIdxIcc r a j ha1 haj hj :=
  dite_eq_left ⟨ha1, haj⟩

private lemma slWPQ_alphaInterval_rec {r i j : ℕ} (hi : 1 ≤ i) (hlt : i < j) (hj : j ≤ r) :
    slWPQ r (alphaInterval r i j) =
      Polynomial.X * (1 + ∑ a ∈ Finset.Icc (i + 1) j, slWPQ r (alphaInterval r i (a - 1))) := by
  let _ : DecidableEq (slCartan r).root := Classical.decEq _
  have hij : i ≤ j := le_of_lt hlt
  have hj1 : 1 ≤ j := le_trans hi hij
  have hsub_ij : Finset.Icc i j ⊆ Finset.Icc 1 r :=
    fun x hx ↦ Finset.mem_Icc.mpr ⟨le_trans hi (Finset.mem_Icc.mp hx).1,
      le_trans (Finset.mem_Icc.mp hx).2 hj⟩
  have hγ_mem : ∀ a ∈ Finset.Icc i j,
      intervalEndRoot r j hj1 hj a ∈ posRootsFinset (slRootSystem r) (slBase r) := by
    intro a ha
    have ha_b := Finset.mem_Icc.mp ha
    rw [intervalEndRoot_eq hj1 hj (le_trans hi ha_b.1) ha_b.2]
    exact posRootIdxIcc_mem_posRootsFinset _ _ _
  have hsplit : ∀ a ∈ Finset.Icc i j,
      (if a = i then (0 : slWeight r) else alphaInterval r i (a - 1)) +
        (slRootSystem r).root (intervalEndRoot r j hj1 hj a) = alphaInterval r i j := by
    intro a ha
    have ha_b := Finset.mem_Icc.mp ha
    rw [intervalEndRoot_eq hj1 hj (le_trans hi ha_b.1) ha_b.2, root_posRootIdxIcc]
    by_cases hai : a = i
    · rw [ite_eq_left hai, hai, zero_add]
    · rw [ite_eq_right hai, ← alphaSubset_Icc, ← alphaSubset_Icc, ← alphaSubset_Icc]
      have hdisj : Disjoint (Finset.Icc i (a - 1)) (Finset.Icc a j) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have := Finset.mem_Icc.mp hx1; have := Finset.mem_Icc.mp hx2; omega
      rw [← alphaSubset_union hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have huniq : ∀ c, IsKostantPartition (slRootSystem r) (slBase r) (alphaInterval r i j) c →
      ∃! a : ℕ, a ∈ Finset.Icc i j ∧ c (intervalEndRoot r j hj1 hj a) = 1 := by
    intro c hc
    have hc_sub : IsKostantPartition (slRootSystem r) (slBase r)
        (alphaSubset r (Finset.Icc i j)) c := by rwa [alphaSubset_Icc]
    have hcoord := simpleRoot_coeff_of_isKostantPartition_subset hsub_ij hc_sub
    have hj_sum := hcoord j (Finset.mem_Icc.mpr ⟨hj1, hj⟩)
    rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hij, le_rfl⟩)] at hj_sum
    obtain ⟨γ₀, hγ₀_filt, hcγ₀_pos⟩ : ∃ γ₀ ∈ posRootsContaining r j, c γ₀ ≠ 0 := by
      by_contra hall; push Not at hall; have h0 := Finset.sum_eq_zero hall; omega
    obtain ⟨hγ₀_pos, u₀, v₀, hu₀, huv₀, hv₀, hγ₀_eq, hj_uv₀⟩ :=
      mem_posRootsContaining_iff.mp hγ₀_filt
    have hu₀_le : c γ₀ ≤ if u₀ ∈ Finset.Icc i j then 1 else 0 := by
      rw [← hcoord u₀ (Finset.mem_Icc.mpr ⟨hu₀, le_trans huv₀ hv₀⟩)]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (mem_posRootsContaining_iff.mpr ⟨hγ₀_pos, u₀, v₀, hu₀, huv₀, hv₀, hγ₀_eq,
          Finset.mem_Icc.mpr ⟨le_rfl, huv₀⟩⟩)
    have hv₀_le : c γ₀ ≤ if v₀ ∈ Finset.Icc i j then 1 else 0 := by
      rw [← hcoord v₀ (Finset.mem_Icc.mpr ⟨le_trans hu₀ huv₀, hv₀⟩)]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (mem_posRootsContaining_iff.mpr ⟨hγ₀_pos, u₀, v₀, hu₀, huv₀, hv₀, hγ₀_eq,
          Finset.mem_Icc.mpr ⟨huv₀, le_rfl⟩⟩)
    have hu₀_ij : u₀ ∈ Finset.Icc i j := by
      by_contra hn; rw [ite_eq_right hn] at hu₀_le; omega
    have hv₀_ij : v₀ ∈ Finset.Icc i j := by
      by_contra hn; rw [ite_eq_right hn] at hv₀_le; omega
    rw [ite_eq_left hu₀_ij] at hu₀_le
    have hv₀_eq_j : v₀ = j := by
      have := (Finset.mem_Icc.mp hj_uv₀).2; have := (Finset.mem_Icc.mp hv₀_ij).2; omega
    subst v₀
    have hcγ₀_1 : c γ₀ = 1 := by omega
    have hγ₀_end : intervalEndRoot r j hj1 hj u₀ = γ₀ :=
      (intervalEndRoot_eq hj1 hj hu₀ huv₀).trans hγ₀_eq.symm
    refine ⟨u₀, ⟨hu₀_ij, hγ₀_end ▸ hcγ₀_1⟩, ?_⟩
    rintro a₁ ⟨ha₁, ha₁_c⟩
    by_contra hne_a
    have ha₁_b := Finset.mem_Icc.mp ha₁
    have ha₁_eq := intervalEndRoot_eq hj1 hj (le_trans hi ha₁_b.1) ha₁_b.2
    have hne_γ : intervalEndRoot r j hj1 hj a₁ ≠ γ₀ := by
      rw [ha₁_eq, hγ₀_eq]; intro h
      exact hne_a (posRootIdxIcc_injective _ _ _ _ _ _ h).1
    have hγ₁_j : intervalEndRoot r j hj1 hj a₁ ∈ posRootsContaining r j :=
      mem_posRootsContaining_iff.mpr ⟨hγ_mem a₁ ha₁, a₁, j, _, _, hj, ha₁_eq,
        Finset.mem_Icc.mpr ⟨ha₁_b.2, le_rfl⟩⟩
    have hpair_sub : ({intervalEndRoot r j hj1 hj a₁, γ₀} : Finset (slCartan r).root) ⊆
        posRootsContaining r j := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hγ₁_j
      · exact (Finset.mem_singleton.mp hx') ▸ hγ₀_filt
    have hle2 : c (intervalEndRoot r j hj1 hj a₁) + c γ₀ ≤
        ∑ δ ∈ posRootsContaining r j, c δ := by
      rw [← Finset.sum_pair hne_γ]; exact Finset.sum_le_sum_of_subset hpair_sub
    rw [hj_sum, ha₁_c, hcγ₀_1] at hle2; omega
  have hnot_in_tail : ∀ a ∈ Finset.Icc i j, ∀ c',
      IsKostantPartition (slRootSystem r) (slBase r)
        (if a = i then 0 else alphaInterval r i (a - 1)) c' →
      c' (intervalEndRoot r j hj1 hj a) = 0 := by
    intro a ha c' hc'
    by_cases hai : a = i
    · rw [ite_eq_left hai] at hc'
      rw [(isKostantPartition_zero_iff (slRootSystem r) (slBase r)).mp hc']; rfl
    · rw [ite_eq_right hai, ← alphaSubset_Icc] at hc'
      have ha_b := Finset.mem_Icc.mp ha
      have hsub' : Finset.Icc i (a - 1) ⊆ Finset.Icc 1 r :=
        fun x hx ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx).1; omega,
          by have := (Finset.mem_Icc.mp hx).2; omega⟩
      have hcoord' := simpleRoot_coeff_of_isKostantPartition_subset hsub' hc' j
        (Finset.mem_Icc.mpr ⟨hj1, hj⟩)
      have hj_not : j ∉ Finset.Icc i (a - 1) := by simp only [Finset.mem_Icc]; omega
      rw [ite_eq_right hj_not] at hcoord'
      have hγ_in : intervalEndRoot r j hj1 hj a ∈ posRootsContaining r j :=
        mem_posRootsContaining_iff.mpr ⟨hγ_mem a ha, a, j, _, _, hj,
          intervalEndRoot_eq hj1 hj (le_trans hi ha_b.1) ha_b.2,
          Finset.mem_Icc.mpr ⟨ha_b.2, le_rfl⟩⟩
      have hle := Finset.single_le_sum (f := c') (fun _ _ ↦ Nat.zero_le _) hγ_in
      omega
  rw [slWPQ_def, abstract_kostantQPartition_fiber_sum (slRootSystem r) (slBase r)
    (alphaInterval r i j) (Finset.Icc i j) (intervalEndRoot r j hj1 hj)
    (fun a ↦ if a = i then 0 else alphaInterval r i (a - 1))
    hγ_mem hsplit huniq hnot_in_tail]
  simp_rw [← slWPQ_def]
  have hicc : Finset.Icc i j = insert i (Finset.Icc (i + 1) j) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : i ∉ Finset.Icc (i + 1) j := by simp
  rw [hicc, Finset.sum_insert hnot_mem, ite_eq_left rfl, slWPQ_zero]
  congr 2
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := Finset.mem_Icc.mp ha
  rw [ite_eq_right (by omega : a ≠ i)]

/-- For $1 \le i \le j \le r$, the Kostant $q$-partition polynomial of the positive root
$\alpha_{i,j}$ is $\wp_q(\alpha_{i,j}) = X (X + 1)^{j - i}$. -/
theorem slWPQ_alphaInterval_eq {r i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    slWPQ r (alphaInterval r i j) = Polynomial.X * (Polynomial.X + 1) ^ (j - i) := by
  have hgeom : ∀ n : ℕ,
      1 + Polynomial.X * ∑ k ∈ Finset.range n, (Polynomial.X + 1 : Polynomial ℤ) ^ k =
        (Polynomial.X + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ihm, pow_succ]; ring
  suffices H : ∀ d i j : ℕ, 1 ≤ i → i ≤ j → j ≤ r → j - i = d →
      slWPQ r (alphaInterval r i j) = Polynomial.X * (Polynomial.X + 1) ^ d from
    H (j - i) i j hi hij hj rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hi hij hj hd
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have hd0 : d = 0 := by omega
      subst hd0
      simp [slWPQ_alphaSimple hi hj]
    · rw [slWPQ_alphaInterval_rec hi hlt hj]
      have hih_sum : ∑ a ∈ Finset.Icc (i + 1) j, slWPQ r (alphaInterval r i (a - 1)) =
          ∑ k ∈ Finset.range d, Polynomial.X * (Polynomial.X + 1) ^ k := by
        refine Finset.sum_bij (fun a _ ↦ a - 1 - i)
          (fun a ha ↦ by rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega)
          (fun a₁ ha₁ a₂ ha₂ h ↦ by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
          (fun k hk ↦ ⟨i + 1 + k, Finset.mem_Icc.mpr ⟨by omega,
            by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
          (fun a ha ↦ ?_)
        rw [Finset.mem_Icc] at ha
        exact ih (a - 1 - i) (by omega) i (a - 1) hi (by omega) (by omega) rfl
      rw [hih_sum, ← Finset.mul_sum, hgeom d]

/-- Translation invariance of $\wp_q$ on positive roots: for $1 \le i \le j \le r$,
$\wp_q(\alpha_{i,j}) = \wp_q(\alpha_{1, j - i + 1})$. -/
theorem slWPQ_alphaInterval_eq_shift {r i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    slWPQ r (alphaInterval r i j) = slWPQ r (alphaInterval r 1 (j - i + 1)) := by
  rw [slWPQ_alphaInterval_eq hi hij hj, slWPQ_alphaInterval_eq le_rfl (by omega) (by omega)]
  have hsub : j - i + 1 - 1 = j - i := by omega
  rw [hsub]

/-! ### Lemma 3.2: Multiplicativity of $\wp_q(\alpha_I)$ across interval partitions -/

private noncomputable def slSimpleSupportFilter (r : ℕ) (I : Finset ℕ) :
    Finset (slCartan r).root :=
  let _ := Classical.propDecidable
  (slBase r).support.filter (fun β ↦ ∃ k : Fin r, β = slSimpleIdx r k ∧ (k : ℕ) + 1 ∈ I)

private lemma mem_slSimpleSupportFilter_iff {r : ℕ} {I : Finset ℕ} {β : (slCartan r).root} :
    β ∈ slSimpleSupportFilter r I ↔
      β ∈ (slBase r).support ∧ ∃ k : Fin r, β = slSimpleIdx r k ∧ (k : ℕ) + 1 ∈ I := by
  let _ := Classical.propDecidable
  exact Finset.mem_filter

private lemma slSimpleSupportFilter_subset (r : ℕ) (I : Finset ℕ) :
    slSimpleSupportFilter r I ⊆ (slBase r).support :=
  fun _ h ↦ (mem_slSimpleSupportFilter_iff.mp h).1

/-- Disjoint separated subsets $I_1, I_2 \subseteq [1, r]$ (`∀ a ∈ I₁, ∀ b ∈ I₂, a + 1 < b`) satisfy
$\wp_q(\alpha_{I_1 \cup I_2}) = \wp_q(\alpha_{I_1}) \wp_q(\alpha_{I_2})$. -/
theorem slWPQ_alphaSubset_union_of_separated {r : ℕ} {I₁ I₂ : Finset ℕ}
    (hI₁ : I₁ ⊆ Finset.Icc 1 r) (hI₂ : I₂ ⊆ Finset.Icc 1 r)
    (hsep : ∀ a ∈ I₁, ∀ b ∈ I₂, a + 1 < b) :
    slWPQ r (alphaSubset r (I₁ ∪ I₂)) =
      slWPQ r (alphaSubset r I₁) * slWPQ r (alphaSubset r I₂) := by
  let _ : DecidableEq (slCartan r).root := Classical.decEq _
  have hdisj_I : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    absurd (hsep x hx1 x hx2) (by omega)
  rcases eq_or_ne r 0 with rfl | hr0
  · have h1 : I₁ = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
      have := Finset.mem_Icc.mp (hI₁ hx); omega
    have h2 : I₂ = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
      have := Finset.mem_Icc.mp (hI₂ hx); omega
    simp [h1, h2]
  · have hJ_disj : Disjoint (slSimpleSupportFilter r I₁) (slSimpleSupportFilter r I₂) := by
      refine Finset.disjoint_left.mpr fun β h1 h2 ↦ ?_
      obtain ⟨_, k₁, rfl, hk₁⟩ := mem_slSimpleSupportFilter_iff.mp h1
      obtain ⟨_, k₂, heq, hk₂⟩ := mem_slSimpleSupportFilter_iff.mp h2
      obtain rfl := slSimpleIdx_injective r heq
      exact Finset.disjoint_left.mp hdisj_I hk₁ hk₂
    have hsum_J : ∀ {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 r),
        alphaSubset r I =
          ∑ β ∈ slSimpleSupportFilter r I, (1 : ℕ) • (slRootSystem r).root β := by
      intro I hI
      rw [alphaSubset_def]
      refine Finset.sum_bij
        (fun m hm ↦ slSimpleIdx r ⟨m - 1, by have := Finset.mem_Icc.mp (hI hm); omega⟩)
        (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) (fun β hβ ↦ ?_) (fun m hm ↦ ?_)
      · have hm' := Finset.mem_Icc.mp (hI hm)
        let k : Fin r := ⟨m - 1, by omega⟩
        have hkm : (k : ℕ) + 1 = m := by change m - 1 + 1 = m; omega
        exact mem_slSimpleSupportFilter_iff.mpr
          ⟨slSimpleIdx_mem_support r k, k, rfl, hkm ▸ hm⟩
      · have h1 := Finset.mem_Icc.mp (hI hm₁)
        have h2 := Finset.mem_Icc.mp (hI hm₂)
        have hfin : m₁ - 1 = m₂ - 1 := Fin.ext_iff.mp (slSimpleIdx_injective r heq)
        omega
      · obtain ⟨_, k, rfl, hkI⟩ := mem_slSimpleSupportFilter_iff.mp hβ
        exact ⟨(k : ℕ) + 1, hkI, congrArg (slSimpleIdx r) (by apply Fin.ext; simp)⟩
      · have hm' := Finset.mem_Icc.mp (hI hm)
        rw [one_smul, ← alphaSimple_eq_root hm'.1 hm'.2]
    have hdisj_add := alphaSubset_union (r := r) hdisj_I
    rw [hdisj_add, slWPQ_def, slWPQ_def, slWPQ_def]
    refine kostantQPartition_add_of_nonStraddling (slRootSystem r) (slBase r)
      (slSimpleSupportFilter_subset r I₁) (slSimpleSupportFilter_subset r I₂) hJ_disj ?_
      (a₁ := fun _ ↦ 1) (a₂ := fun _ ↦ 1) (hsum_J hI₁) (hsum_J hI₂)
    intro α hα f hf hf_union
    obtain ⟨u, v, hu, huv, hv, hα_eq⟩ := exists_Icc_of_mem_posRootsFinset hα
    have hf_coeff : ∀ m : Fin r,
        f ⟨slSimpleIdx r m, slSimpleIdx_mem_support r m⟩ =
          if (m : ℕ) + 1 ∈ Finset.Icc u v then 1 else 0 := by
      let cF : ℕ → ℕ := fun n ↦
        if hn : 1 ≤ n ∧ n ≤ r then
          f ⟨slSimpleIdx r ⟨n - 1, by omega⟩, slSimpleIdx_mem_support r _⟩
        else 0
      have hf_sum : (∑ k : (slBase r).support, f k • (slRootSystem r).root k.1) =
          ∑ n ∈ Finset.Icc 1 r, (cF n : ℂ) • alphaSimple r n := by
        symm
        refine Finset.sum_bij
          (fun n hn ↦ ⟨slSimpleIdx r ⟨n - 1, by rw [Finset.mem_Icc] at hn; omega⟩,
            slSimpleIdx_mem_support r _⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun n₁ hn₁ n₂ hn₂ h ↦ by
            rw [Finset.mem_Icc] at hn₁ hn₂
            have h' : n₁ - 1 = n₂ - 1 :=
              Fin.ext_iff.mp (slSimpleIdx_injective r (congrArg Subtype.val h))
            omega)
          (fun k _ ↦ by
            obtain ⟨m, hm⟩ := mem_support_slBase_iff.mp k.2
            exact ⟨(m : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩, Subtype.ext hm.symm⟩)
          (fun n hn ↦ ?_)
        have hn' := Finset.mem_Icc.mp hn
        dsimp only [cF]
        rw [dite_eq_left ⟨hn'.1, hn'.2⟩, Nat.cast_smul_eq_nsmul, alphaSimple_eq_root hn'.1 hn'.2]
      let dUV : ℕ → ℕ := fun n ↦ if n ∈ Finset.Icc u v then 1 else 0
      have huv_icc : Finset.Icc u v ⊆ Finset.Icc 1 r := fun n hn ↦
        Finset.mem_Icc.mpr ⟨le_trans hu (Finset.mem_Icc.mp hn).1,
          le_trans (Finset.mem_Icc.mp hn).2 hv⟩
      have hα_sum : alphaInterval r u v =
          ∑ n ∈ Finset.Icc 1 r, (dUV n : ℂ) • alphaSimple r n := by
        rw [← alphaSubset_Icc]
        exact alphaSubset_eq_sum_indicator huv_icc dUV (fun _ _ ↦ rfl)
      have hdiff : ∑ n ∈ Finset.Icc 1 r,
          ((cF n : ℂ) - (dUV n : ℂ)) • alphaSimple r n = 0 :=
        sum_sub_smul_eq_zero_of_eq (Finset.Icc 1 r) cF dUV (alphaSimple r)
          (hf.trans hf_sum) (hα_eq.trans hα_sum)
      intro m
      have hcm : cF ((m : ℕ) + 1) = dUV ((m : ℕ) + 1) :=
        Nat.cast_injective (R := ℂ)
          (sub_eq_zero.mp (coeff_eq_zero_of_sum_alphaSimple_eq_zero r _ hdiff (by omega) m.isLt))
      have hcF_m : cF ((m : ℕ) + 1) = f ⟨slSimpleIdx r m, slSimpleIdx_mem_support r m⟩ :=
        dite_eq_left ⟨by omega, m.isLt⟩
      exact hcF_m.symm.trans hcm
    clear hdisj_add hsum_J hf hα_eq hα α
    have huv_sub : Finset.Icc u v ⊆ I₁ ∪ I₂ := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hu (Finset.mem_Icc.mp hn).1
      have hnr : n ≤ r := le_trans (Finset.mem_Icc.mp hn).2 hv
      let m0 : Fin r := ⟨n - 1, by omega⟩
      have hm0 : (m0 : ℕ) + 1 = n := by change n - 1 + 1 = n; omega
      have hne : f ⟨slSimpleIdx r m0, slSimpleIdx_mem_support r m0⟩ ≠ 0 := by
        rw [hf_coeff m0, hm0, ite_eq_left hn]
        omega
      cases Finset.mem_union.mp
          (hf_union ⟨slSimpleIdx r m0, slSimpleIdx_mem_support r m0⟩ hne) with
      | inl h1 =>
        obtain ⟨_, k, hk_eq, hkI₁⟩ := mem_slSimpleSupportFilter_iff.mp h1
        obtain rfl := slSimpleIdx_injective r hk_eq
        exact Finset.mem_union_left _ (hm0 ▸ hkI₁)
      | inr h2 =>
        obtain ⟨_, k, hk_eq, hkI₂⟩ := mem_slSimpleSupportFilter_iff.mp h2
        obtain rfl := slSimpleIdx_injective r hk_eq
        exact Finset.mem_union_right _ (hm0 ▸ hkI₂)
    have hmem_uv_of_ne : ∀ (k : (slBase r).support) (m : Fin r),
        (k : (slCartan r).root) = slSimpleIdx r m → f k ≠ 0 → (m : ℕ) + 1 ∈ Finset.Icc u v := by
      intro k m hm_eq hk_ne
      have hk_sub : k = ⟨slSimpleIdx r m, slSimpleIdx_mem_support r m⟩ := Subtype.ext hm_eq
      rw [hk_sub, hf_coeff m] at hk_ne
      by_cases hin : (m : ℕ) + 1 ∈ Finset.Icc u v
      · exact hin
      · rw [ite_eq_right hin] at hk_ne
        exact absurd rfl hk_ne
    cases Finset.mem_union.mp (huv_sub (Finset.mem_Icc.mpr ⟨le_rfl, huv⟩)) with
    | inl hu1 =>
      left
      intro k hk_ne
      have hmem_m := mem_support_slBase_iff.mp k.2
      let m := hmem_m.choose
      have hm_eq : (k : (slCartan r).root) = slSimpleIdx r m := hmem_m.choose_spec
      have hm_in := hmem_uv_of_ne k m hm_eq hk_ne
      have hall_I₁ : ∀ n, u ≤ n → n ≤ v → n ∈ I₁ := by
        intro n hun
        induction n, hun using Nat.le_induction with
        | base => intro _; exact hu1
        | succ n hun ihn =>
          intro hnv
          have hn1 := ihn (by omega)
          cases Finset.mem_union.mp (huv_sub (Finset.mem_Icc.mpr ⟨by omega, hnv⟩)) with
          | inl h1 => exact h1
          | inr h2 => exact absurd (hsep n hn1 (n + 1) h2) (by omega)
      exact mem_slSimpleSupportFilter_iff.mpr ⟨k.2, m, hm_eq,
        hall_I₁ ((m : ℕ) + 1) (Finset.mem_Icc.mp hm_in).1 (Finset.mem_Icc.mp hm_in).2⟩
    | inr hu2 =>
      right
      intro k hk_ne
      have hmem_m := mem_support_slBase_iff.mp k.2
      let m := hmem_m.choose
      have hm_eq : (k : (slCartan r).root) = slSimpleIdx r m := hmem_m.choose_spec
      have hm_in := hmem_uv_of_ne k m hm_eq hk_ne
      have hall_I₂ : ∀ n, u ≤ n → n ≤ v → n ∈ I₂ := by
        intro n hun
        induction n, hun using Nat.le_induction with
        | base => intro _; exact hu2
        | succ n _ _ =>
          intro hnv
          cases Finset.mem_union.mp (huv_sub (Finset.mem_Icc.mpr ⟨by omega, hnv⟩)) with
          | inl h1 => exact absurd (hsep (n + 1) h1 u hu2) (by omega)
          | inr h2 => exact h2
      exact mem_slSimpleSupportFilter_iff.mpr ⟨k.2, m, hm_eq,
        hall_I₂ ((m : ℕ) + 1) (Finset.mem_Icc.mp hm_in).1 (Finset.mem_Icc.mp hm_in).2⟩

private lemma pairwise_of_isChain_gap {L : List (ℕ × ℕ)} (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (h : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1)) :
    L.Pairwise (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.isChain_cons_cons] at h
      have hle_tail : ∀ p ∈ b :: L', p.1 ≤ p.2 := fun p hp ↦ hle p (List.mem_cons_of_mem a hp)
      have ih' := ih hle_tail h.2
      rw [List.pairwise_cons]
      refine ⟨fun c hc ↦ ?_, ih'⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · have hbc := (List.pairwise_cons.mp ih').1 c hc
        have hble : b.1 ≤ b.2 := hle_tail b List.mem_cons_self
        omega

/-- For any $I \subseteq [1, r]$ with canonical interval partition
$I = \bigsqcup_{x=1}^{n(I)} [i_x, j_x]$,
\[
  \wp_q(\alpha_I) = \prod_{(i_x, j_x) \in \mathrm{part}(I)} \wp_q(\alpha_{i_x, j_x}).
\] -/
theorem slWPQ_alphaSubset_eq_prod {r : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 r) :
    slWPQ r (alphaSubset r I) =
      (I.intervalPartition.map (fun p : ℕ × ℕ ↦ slWPQ r (alphaInterval r p.1 p.2))).prod := by
  have hmem_foldr : ∀ (L : List (ℕ × ℕ)) (x : ℕ),
      x ∈ (L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2)).foldr (· ∪ ·) ∅ ↔
        ∃ p ∈ L, x ∈ Finset.Icc p.1 p.2 := by
    intro L x
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons]
      rw [ih]
      exact ⟨fun h ↦ h.elim (fun hp ↦ ⟨p, Or.inl rfl, hp⟩) (fun ⟨q, hq, hxq⟩ ↦ ⟨q, Or.inr hq, hxq⟩),
        fun ⟨q, hq, hxq⟩ ↦ hq.elim (fun h ↦ Or.inl (h ▸ hxq)) (fun h ↦ Or.inr ⟨q, h, hxq⟩)⟩
  have hunion_eq : I = (I.intervalPartition.map
      (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2)).foldr (· ∪ ·) ∅ := by
    ext x
    rw [Finset.mem_iff_exists_mem_intervalPartition, hmem_foldr]
  have hfoldr_prod : ∀ L : List (ℕ × ℕ),
      (∀ p ∈ L, p.1 ≤ p.2) →
      L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) →
      (∀ p ∈ L, Finset.Icc p.1 p.2 ⊆ Finset.Icc 1 r) →
      slWPQ r (alphaSubset r ((L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2)).foldr (· ∪ ·) ∅)) =
        (L.map (fun p : ℕ × ℕ ↦ slWPQ r (alphaInterval r p.1 p.2))).prod := by
    intro L
    induction L with
    | nil => intro _ _ _; simp
    | cons p L ih =>
      intro hle hch hsub_all
      have hpw := pairwise_of_isChain_gap hle hch
      have hpw_cons := List.pairwise_cons.mp hpw
      have hle_L : ∀ q ∈ L, q.1 ≤ q.2 := fun q hq ↦ hle q (List.mem_cons_of_mem p hq)
      have hch_L : L.IsChain (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1) := by
        cases L with
        | nil => simp
        | cons q L' => exact (List.isChain_cons_cons.mp hch).2
      have hsub_L : ∀ q ∈ L, Finset.Icc q.1 q.2 ⊆ Finset.Icc 1 r :=
        fun q hq ↦ hsub_all q (List.mem_cons_of_mem p hq)
      let U_L := (L.map (fun q : ℕ × ℕ ↦ Finset.Icc q.1 q.2)).foldr (· ∪ ·) ∅
      have hUL_sub : U_L ⊆ Finset.Icc 1 r := fun b hb ↦ by
        obtain ⟨q, hq, hbq⟩ := (hmem_foldr L b).mp hb
        exact hsub_L q hq hbq
      have hsep : ∀ a ∈ Finset.Icc p.1 p.2, ∀ b ∈ U_L, a + 1 < b := by
        intro a ha b hb
        obtain ⟨q, hq, hbq⟩ := (hmem_foldr L b).mp hb
        have hpq := hpw_cons.1 q hq
        rw [Finset.mem_Icc] at ha hbq; omega
      simp only [List.map_cons, List.foldr_cons, List.prod_cons]
      rw [slWPQ_alphaSubset_union_of_separated (hsub_all p List.mem_cons_self) hUL_sub hsep,
        alphaSubset_Icc, ih hle_L hch_L hsub_L]
  conv_lhs => rw [hunion_eq]
  exact hfoldr_prod I.intervalPartition
    (fun _ hp ↦ Finset.le_of_mem_intervalPartition hp)
    (Finset.isChain_intervalPartition I)
    (fun p hp x hx ↦ hI (Finset.mem_iff_exists_mem_intervalPartition.mpr ⟨p, hp, hx⟩))

/-- Closed-form polynomial formula for $\wp_q(\alpha_S)$ ($S \subseteq [1, r]$), independent of the
ambient rank $r$ and invariant under right shifts:
$\wp_q(\alpha_S) = \prod_{(a, b) \in \mathrm{part}(S)} X (X + 1)^{b - a}$. -/
theorem slWPQ_alphaSubset_eq_intervalProd {r : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 r) :
    slWPQ r (alphaSubset r S) =
      (S.intervalPartition.map
        (fun p : ℕ × ℕ ↦ Polynomial.X * (Polynomial.X + 1) ^ (p.2 - p.1))).prod := by
  rw [slWPQ_alphaSubset_eq_prod hS]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  have hp_le := Finset.le_of_mem_intervalPartition hp
  have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp
    (hS (Finset.mem_iff_exists_mem_intervalPartition.mpr
      ⟨p, hp, Finset.left_mem_Icc.mpr hp_le⟩))).1
  have hp2 : p.2 ≤ r := (Finset.mem_Icc.mp
    (hS (Finset.mem_iff_exists_mem_intervalPartition.mpr
      ⟨p, hp, Finset.right_mem_Icc.mpr hp_le⟩))).2
  exact slWPQ_alphaInterval_eq hp1 hp_le hp2

/-- Rank- and shift-invariance of $\wp_q(\alpha_S)$: for any $S \subseteq [1, t]$ and shift $k$
with $t + k \le r$, $\wp_q^{(r)}(\alpha_{S + k}) = \wp_q^{(t)}(\alpha_S)$. -/
theorem slWPQ_alphaSubset_shift_rank {r t k : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 t) (htr : t + k ≤ r) :
    slWPQ r (alphaSubset r (S.map (addRightEmbedding k))) = slWPQ t (alphaSubset t S) := by
  have hSk : S.map (addRightEmbedding k) ⊆ Finset.Icc 1 r := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hx' := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨by simp; omega, by simp; omega⟩
  rw [slWPQ_alphaSubset_eq_intervalProd hSk, slWPQ_alphaSubset_eq_intervalProd hS,
    Finset.intervalPartition_map_addRightEmbedding, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  have hp : (p.2 + k) - (p.1 + k) = p.2 - p.1 := by omega
  rw [hp]


end Papers.arxiv_2603_20053
