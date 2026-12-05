module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Zhang, Rulin Shen, "On Zappa's question
   in the case of alternating groups", arXiv:2603.09369, https://arxiv.org/abs/2603.09369.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2603_09369.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Iterated Wreath Sylow Subgroups of Symmetric Groups

This module formalizes the block decomposition of `Ω_k` and properties of `σ_k` (Section 2,
Lemma 2.2), the inductive semidirect-product Sylow construction `P_k` together with the general
inductive Claim (Lemma 2.4), the block Sylow subgroups `P_{k-1}^{σ_k^i}` (Corollary 2.5), the
point-stabilizer Sylow subgroups `Q_k` (Lemma 2.6), direct-product Sylow subgroups `P × Q` of
`S_n` (Lemma 2.7), and transitivity of Sylow `p`-subgroups of `S_{p^k}` (Section 3, Lemma 3.1)
from Ru Zhang and Rulin Shen, *On Zappa's question in the case of alternating groups*
(`arXiv:2603.09369`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_09369.pairwiseDisjoint_omegaBlock`, `omegaPow_eq_biUnion_omegaBlock`,
  `orderOf_sigmaNat`, `orderOf_sigmaPerm`, `image_pow_sigmaNat_omegaPow`: block partition and
  action of `σ_k`.
* `Papers.arxiv_2603_09369.sylowStepBaseMulEquiv`, `sylowStepSemidirectMulEquiv`,
  `coe_sylowStepSemidirectMulEquiv_apply`, `sylowStepNat`, `coe_sylowStepNat`, `mem_sylowStepNat`:
  general inductive Claim that for `Q ∈ \mathrm{Syl}_p(S_{Ω_k})`,
  `⟨Q, σ_{k+1}⟩ = (∏_{i=0}^{p-1} Q^{σ_{k+1}^i}) ⋊ ⟨σ_{k+1}⟩ ∈ \mathrm{Syl}_p(S_{Ω_{k+1}})`.
* `Papers.arxiv_2603_09369.subgroupPkBaseMulEquiv`, `subgroupPkSemidirectMulEquiv`,
  `sylowPkNat`, `sylowPk`, `sylowPkBlockNat`, `sylowPkBlock`: Sylow structure of `P_k` and its
  block conjugates.
* `Papers.arxiv_2603_09369.subgroupQkNat_le_subgroupPkNat`, `sylowQkNat`, `sylowQk`:
  point-stabilizer Sylow subgroups `Q_k ∈ \mathrm{Syl}_p(S_{Ω_k \ {1}})`.
* `Papers.arxiv_2603_09369.sylowProdSubtypeCongr`, `sylowProdSubtypeCongrOfModNeZero`,
  `div_pow_log_mod_ne_zero`: direct-product Sylow `p`-subgroups `P × Q ∈ \mathrm{Syl}_p(S_Ω)`.
* `Papers.arxiv_2603_09369.instIsPretransitiveSubgroupPk`,
  `isPretransitive_sylow_perm_prime_pow`: transitivity of Sylow `p`-subgroups of `S_{p^k}`.

## Source correspondence

* Section 2, Lemma 2.2: `omegaPow_eq_biUnion_omegaBlock`,
  `pairwiseDisjoint_omegaBlock`, `sigmaNat_mem_symSubgroup`, `orderOf_sigmaNat`,
  `image_pow_sigmaNat_omegaPow`.
* Section 2, Lemma 2.4 & Claim: `sylowStepSemidirectMulEquiv`,
  `sylowStepNat`, `subgroupPkSemidirectMulEquiv`, `sylowPkNat`, `sylowPk`.
* Section 2, Corollary 2.5: `sylowPkBlockNat`,
  `sylowPkBlock`.
* Section 2, Lemma 2.6: `subgroupQkNat_le_subgroupPkNat`, `sylowQkNat`, `sylowQk`.
* Section 2, Lemma 2.7: `sylowProdSubtypeCongr`,
  `sylowProdSubtypeCongrOfModNeZero`.
* Section 3, Lemma 3.1: `isPretransitive_sylow_perm_prime_pow`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2603_09369

/-! ### Block decomposition and properties of `σ_k` -/

/-- The blocks `Ω_{k, i}` (`i : Fin p`) are pairwise disjoint. -/
theorem pairwiseDisjoint_omegaBlock (p k : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin p)) (omegaBlock p k) := by
  intro i _ j _ hij; change Disjoint (omegaBlock p k i) (omegaBlock p k j)
  rw [Finset.disjoint_left]; intro x hxi hxj; rw [mem_omegaBlock] at hxi hxj
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hle : (i.val + 1) * p ^ k ≤ j.val * p ^ k := Nat.mul_le_mul_right _ hlt
    have hexp : p ^ k + i.val * p ^ k = (i.val + 1) * p ^ k := by ring
    omega
  · exact hij (Fin.ext heq)
  · have hle : (j.val + 1) * p ^ k ≤ i.val * p ^ k := Nat.mul_le_mul_right _ hgt
    have hexp : p ^ k + j.val * p ^ k = (j.val + 1) * p ^ k := by ring
    omega

/-- For `0 < k` and prime `p`, `Ω_k` is the disjoint union of `Ω_{k-1, i}` over `i : Fin p`. -/
theorem omegaPow_eq_biUnion_omegaBlock {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) :
    omegaPow p k = Finset.univ.biUnion (omegaBlock p (k - 1)) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ omegaBlock_subset_omegaPow hk i hi⟩
  rw [mem_omegaPow] at hx
  have hpk1 : 0 < p ^ (k - 1) := Nat.pow_pos hp.out.pos
  have hpk : p ^ k = p ^ (k - 1) * p := by rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hk]
  have hdiv : (x - 1) / p ^ (k - 1) * p ^ (k - 1) + (x - 1) % p ^ (k - 1) = x - 1 := by
    have := Nat.div_add_mod (x - 1) (p ^ (k - 1)); linarith
  have hq : (x - 1) / p ^ (k - 1) < p := Nat.div_lt_of_lt_mul (by omega)
  have hr : (x - 1) % p ^ (k - 1) < p ^ (k - 1) := Nat.mod_lt _ hpk1
  have hx1 : x = (x - 1) + 1 := (Nat.sub_add_cancel hx.1).symm
  refine ⟨⟨(x - 1) / p ^ (k - 1), hq⟩, mem_omegaBlock.mpr ⟨?_, ?_⟩⟩
  · change 1 + (x - 1) / p ^ (k - 1) * p ^ (k - 1) ≤ x
    linarith [Nat.zero_le ((x - 1) % p ^ (k - 1))]
  · change x ≤ p ^ (k - 1) + (x - 1) / p ^ (k - 1) * p ^ (k - 1); linarith

/-- For `0 < k` and prime `p`, `σ_k` has order `p` in `Perm ℕ`. -/
theorem orderOf_sigmaNat {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) :
    orderOf (sigmaNat p k) = p := by
  refine orderOf_eq_prime ?_ ?_
  · ext x; by_cases hx : x ∈ omegaPow p k
    · rw [omegaPow_eq_biUnion_omegaBlock (p := p) hk, Finset.mem_biUnion] at hx
      obtain ⟨i, -, hxi⟩ := hx; rw [mem_omegaBlock] at hxi
      let j : ℕ := x - i.val * p ^ (k - 1)
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ p ^ (k - 1) := by omega
      have hxj : (sigmaNat p k ^ i.val) j = x := by
        rw [pow_sigmaNat_apply hp.out.pos hk hj1 hj2 i]; omega
      have hpow_p : sigmaNat p k ^ p = sigmaNat p k * sigmaNat p k ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
      have hpj : (sigmaNat p k ^ p) j = j := by
        rw [hpow_p, Equiv.Perm.mul_apply]
        have hlast := pow_sigmaNat_apply hp.out.pos hk hj1 hj2
          ⟨p - 1, Nat.sub_lt hp.out.pos zero_lt_one⟩
        dsimp at hlast; rw [hlast]; exact sigmaNat_apply_last_block hp.out.pos hk hj1 hj2
      calc (sigmaNat p k ^ p) x = (sigmaNat p k ^ p) ((sigmaNat p k ^ i.val) j) := by rw [hxj]
        _ = (sigmaNat p k ^ i.val) ((sigmaNat p k ^ p) j) := by
          simp only [← Equiv.Perm.mul_apply, ← pow_add, add_comm p i.val]
        _ = x := by rw [hpj, hxj]
    · exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (sigmaNat_apply_of_notMem hx) p
  · intro h1
    have hval := congrArg (fun f : Equiv.Perm ℕ ↦ f 1) h1
    have happ := sigmaNat_apply_add_mul hp.out.pos hk le_rfl (Nat.one_le_pow _ _ hp.out.pos)
      (r := 0) (by simpa using hp.out.one_lt)
    simp only [zero_mul, add_zero, zero_add, one_mul, Equiv.Perm.one_apply] at happ hval
    have : 0 < p ^ (k - 1) := Nat.pow_pos hp.out.pos; omega

/-- For `0 < k` and prime `p`, `σ_k` restricted to `Perm (omegaPow p k)` has order `p`. -/
theorem orderOf_sigmaPerm {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    orderOf (sigmaPerm p k) = p := by
  rw [← orderOf_injective Equiv.Perm.ofSubtype Equiv.Perm.ofSubtype_injective (sigmaPerm p k),
    ofSubtype_sigmaPerm, orderOf_sigmaNat hk]

/-- For `0 < k`, prime `p`, and `i : Fin p`, `σ_k ^ i` maps `Ω_{k-1}` onto `Ω_{k-1, i}`. -/
theorem image_pow_sigmaNat_omegaPow {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) (i : Fin p) :
    (omegaPow p (k - 1)).image (sigmaNat p k ^ i.val) = omegaBlock p (k - 1) i := by
  ext y; simp only [Finset.mem_image, mem_omegaPow, mem_omegaBlock]
  refine ⟨fun ⟨j, ⟨hj1, hj2⟩, hy⟩ ↦ ?_, fun ⟨hy1, hy2⟩ ↦ ⟨y - i.val * p ^ (k - 1),
    ⟨by omega, by omega⟩, by rw [pow_sigmaNat_apply hp.out.pos hk (by omega) (by omega) i]; omega⟩⟩
  rw [← hy, pow_sigmaNat_apply hp.out.pos hk hj1 hj2 i]; omega

theorem setImage_pow_sigmaNat_omegaPow {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (i : Fin p) :
    (sigmaNat p k ^ i.val) '' (omegaPow p (k - 1) : Set ℕ) = (omegaBlock p (k - 1) i : Set ℕ) := by
  rw [← Finset.coe_image, image_pow_sigmaNat_omegaPow hk i]

/-- Each conjugate block subgroup `P_k^{σ_{k+1}^i}` is supported inside `Ω_{k, i}`. -/
theorem subgroupPkBlockNat_le_symSubgroup {p : ℕ} [Fact p.Prime] (k : ℕ) (i : Fin p) :
    subgroupPkBlockNat p k i ≤ symSubgroup (omegaBlock p k i : Set ℕ) := by
  have himg : (sigmaNat p (k + 1) ^ i.val) '' (omegaPow p k : Set ℕ) =
      (omegaBlock p k i : Set ℕ) := setImage_pow_sigmaNat_omegaPow (Nat.succ_pos k) i
  rw [subgroupPkBlockNat_def, ← himg, ← conj_symSubgroup]
  exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (subgroupPkNat_le_symSubgroup p k)

theorem conj_subgroupPkNat_le_symSubgroup {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (i : Fin p) :
    MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1) ≤
      symSubgroup (omegaBlock p (k - 1) i : Set ℕ) := by
  rw [← subgroupPkBlockNat_sub_one hk i]; exact subgroupPkBlockNat_le_symSubgroup (k - 1) i

@[simp] theorem map_ofSubtype_subgroupPkBlock {p : ℕ} [Fact p.Prime] (k : ℕ) (i : Fin p) :
    (subgroupPkBlock p k i).map Equiv.Perm.ofSubtype = subgroupPkBlockNat p k i := by
  rw [subgroupPkBlock_def]
  exact Subgroup.map_comap_eq_self ((range_ofSubtype_eq_symSubgroup (omegaBlock p k i)).symm ▸
    subgroupPkBlockNat_le_symSubgroup k i)

/-! ### General inductive wreath step and semidirect product structure of `P_k` -/

private noncomputable def piBlockMulEquiv {p m : ℕ} {F : Fin p → Subgroup (Equiv.Perm ℕ)}
    (hF : ∀ i : Fin p, F i ≤ symSubgroup (omegaBlock p m i : Set ℕ)) :
    ((i : Fin p) → ↥(F i)) ≃* ↥(⨆ i : Fin p, F i) := by
  have hcomm : Pairwise fun i j : Fin p ↦ ∀ x y : Equiv.Perm ℕ,
      x ∈ F i → y ∈ F j → Commute x y := fun i j hij x y hx hy ↦
    commute_of_mem_symSubgroup_disjoint
      (Finset.disjoint_coe.mpr (pairwiseDisjoint_omegaBlock p m (Set.mem_univ i)
        (Set.mem_univ j) hij)) (hF i hx) (hF j hy)
  have hind : iSupIndep F := fun i ↦ by
    let U : Set ℕ := ⋃ (j : Fin p) (_ : j ≠ i), (omegaBlock p m j : Set ℕ)
    have hdisj : Disjoint (omegaBlock p m i : Set ℕ) U :=
      Set.disjoint_iUnion₂_right.mpr fun j hji ↦ Finset.disjoint_coe.mpr
        (pairwiseDisjoint_omegaBlock p m (Set.mem_univ i) (Set.mem_univ j) hji.symm)
    have hle : (⨆ (j : Fin p) (_ : j ≠ i), F j) ≤ symSubgroup U :=
      iSup₂_le fun j hji ↦ (hF j).trans (symSubgroup_mono
        (Set.subset_iUnion₂ (s := fun j (_ : j ≠ i) ↦ (omegaBlock p m j : Set ℕ)) j hji))
    exact (disjoint_symSubgroup_of_disjoint hdisj).mono (hF i) hle
  let f := Subgroup.noncommPiCoprod hcomm
  have hinj : Function.Injective f := Subgroup.injective_noncommPiCoprod_of_iSupIndep hind
  exact (MulEquiv.ofBijective f.rangeRestrict
    ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr Subgroup.noncommPiCoprod_range)

private theorem coe_piBlockMulEquiv_mulSingle {p m : ℕ} {F : Fin p → Subgroup (Equiv.Perm ℕ)}
    (hF : ∀ i : Fin p, F i ≤ symSubgroup (omegaBlock p m i : Set ℕ))
    (i : Fin p) (x : ↥(F i)) : (piBlockMulEquiv hF (Pi.mulSingle i x) : Equiv.Perm ℕ) = x := by
  dsimp [piBlockMulEquiv]
  exact Subgroup.noncommPiCoprod_mulSingle i x

private theorem conj_le_symSubgroup_of_le {p k : ℕ} [Fact p.Prime] {Q : Subgroup (Equiv.Perm ℕ)}
    (hQ : Q ≤ symSubgroup (omegaPow p k : Set ℕ)) (i : Fin p) :
    MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q ≤ symSubgroup (omegaBlock p k i : Set ℕ) := by
  have himg : (sigmaNat p (k + 1) ^ i.val) '' (omegaPow p k : Set ℕ) =
      (omegaBlock p k i : Set ℕ) := setImage_pow_sigmaNat_omegaPow (Nat.succ_pos k) i
  rw [← himg, ← conj_symSubgroup]
  exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hQ

/-- Direct-product isomorphism `∏_{i : Fin p} Q^{σ_{k+1}^i} ≃* ⨆ i : Fin p, Q^{σ_{k+1}^i}` for
any subgroup `Q ≤ S_{Ω_k}`. -/
noncomputable def sylowStepBaseMulEquiv {p k : ℕ} [Fact p.Prime] {Q : Subgroup (Equiv.Perm ℕ)}
    (hQ : Q ≤ symSubgroup (omegaPow p k : Set ℕ)) :
    ((i : Fin p) → ↥(MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q)) ≃*
      ↥(⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q) :=
  piBlockMulEquiv (conj_le_symSubgroup_of_le hQ)

private theorem smul_sigmaNat_stepBase_le {p k : ℕ} [hp : Fact p.Prime]
    (Q : Subgroup (Equiv.Perm ℕ)) (m : ℕ) :
    MulAut.conj (sigmaNat p (k + 1) ^ m) •
      (⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q) ≤
      ⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q := by
  let F : Fin p → Subgroup (Equiv.Perm ℕ) :=
    fun i ↦ MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q
  rw [Subgroup.pointwise_smul_def]
  change (⨆ i : Fin p, F i).map (MulAut.conj (sigmaNat p (k + 1) ^ m)).toMonoidHom ≤
    ⨆ i : Fin p, F i
  rw [Subgroup.map_iSup]
  refine iSup_le fun i ↦ ?_
  let j : Fin p := ⟨(m + i.val) % p, Nat.mod_lt _ hp.out.pos⟩
  have hpow : sigmaNat p (k + 1) ^ m * sigmaNat p (k + 1) ^ i.val =
      sigmaNat p (k + 1) ^ j.val := by
    rw [← pow_add]
    have hmod : sigmaNat p (k + 1) ^ ((m + i.val) % orderOf (sigmaNat p (k + 1))) =
        sigmaNat p (k + 1) ^ (m + i.val) := pow_mod_orderOf (sigmaNat p (k + 1)) (m + i.val)
    rw [← hmod, orderOf_sigmaNat (p := p) (Nat.succ_pos k)]
  have heq : (F i).map (MulAut.conj (sigmaNat p (k + 1) ^ m)).toMonoidHom = F j := by
    change MulAut.conj (sigmaNat p (k + 1) ^ m) • F i = F j
    dsimp [F]; rw [smul_smul, ← map_mul, hpow]
  exact heq.le.trans (le_iSup F j)

/-- `⟨σ_{k+1}⟩` normalizes `⨆ i : Fin p, Q^{σ_{k+1}^i}` for every `Q ≤ Perm ℕ`. -/
theorem zpowers_sigmaNat_le_normalizer_stepBase {p k : ℕ} [hp : Fact p.Prime]
    (Q : Subgroup (Equiv.Perm ℕ)) :
    Subgroup.zpowers (sigmaNat p (k + 1)) ≤ Subgroup.normalizer
      (((⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q :
        Subgroup (Equiv.Perm ℕ)) : Set (Equiv.Perm ℕ))) := by
  rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
  have h1 := smul_sigmaNat_stepBase_le (p := p) (k := k) Q 1
  have h2 := smul_sigmaNat_stepBase_le (p := p) (k := k) Q (p - 1)
  have hinv : sigmaNat p (k + 1) ^ (p - 1) = (sigmaNat p (k + 1))⁻¹ := by
    apply mul_left_cancel (a := sigmaNat p (k + 1))
    have hpow1 : sigmaNat p (k + 1) ^ p = 1 := by
      simpa [orderOf_sigmaNat (p := p) (Nat.succ_pos k)] using
        pow_orderOf_eq_one (sigmaNat p (k + 1))
    rw [← pow_succ', Nat.sub_add_cancel hp.out.pos, mul_inv_cancel, hpow1]
  intro h; refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · simpa [MulAut.conj_apply] using
      h1 (Subgroup.smul_mem_pointwise_smul h (MulAut.conj (sigmaNat p (k + 1) ^ 1)) _ hh)
  · simpa [hinv, MulAut.conj_apply, mul_assoc] using
      h2 (Subgroup.smul_mem_pointwise_smul (sigmaNat p (k + 1) * h * (sigmaNat p (k + 1))⁻¹)
        (MulAut.conj (sigmaNat p (k + 1) ^ (p - 1))) _ hh)

/-- For `Q ≤ S_{Ω_k}`, `⨆ i : Fin p, Q^{σ_{k+1}^i}` and `⟨σ_{k+1}⟩` intersect trivially. -/
theorem disjoint_stepBase_zpowers_sigmaNat {p k : ℕ} [hp : Fact p.Prime]
    {Q : Subgroup (Equiv.Perm ℕ)} (hQ : Q ≤ symSubgroup (omegaPow p k : Set ℕ)) :
    Disjoint (⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q)
      (Subgroup.zpowers (sigmaNat p (k + 1))) := by
  rw [Subgroup.disjoint_def]
  let S : Subgroup (Equiv.Perm ℕ) :=
    { carrier := {g | ∀ x, g x ∈ omegaPow p k ↔ x ∈ omegaPow p k}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun hg₁ hg₂ x ↦ (hg₁ _).trans (hg₂ x)
      inv_mem' := fun {g} hg x ↦ by simpa using (hg (g⁻¹ x)).symm }
  have hbase_le : (⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q) ≤ S :=
    iSup_le fun i ↦ by
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, hp.out.pos⟩ := Fin.ext hi0
        rw [hi]; simp only [pow_zero, map_one, one_smul]
        exact fun g hg x ↦ apply_mem_iff_of_mem_symSubgroup (hQ hg) x
      · intro g hg x
        have hsub := conj_le_symSubgroup_of_le hQ i hg
        have hdisj : Disjoint (omegaPow p k) (omegaBlock p k i) := by
          rw [← omegaBlock_mk_zero hp.out.pos k]
          exact pairwiseDisjoint_omegaBlock p k (Set.mem_univ _) (Set.mem_univ _)
            fun h ↦ hi0 (congrArg Fin.val h).symm
        refine ⟨fun hgx ↦ ?_, fun hx ↦ ?_⟩
        · by_contra hx
          have hx_blk : x ∈ omegaBlock p k i :=
            Classical.byContradiction fun hnb ↦
              hx (mem_symSubgroup.mp hsub x (by simpa using hnb) ▸ hgx)
          exact Finset.disjoint_left.mp hdisj hgx
            ((apply_mem_iff_of_mem_symSubgroup hsub x).mpr hx_blk)
        · rw [mem_symSubgroup.mp hsub x (by simpa using Finset.disjoint_left.mp hdisj hx)]
          exact hx
  intro g hgB hgz
  have hg1 : g 1 ∈ omegaPow p k :=
    (hbase_le hgB 1).mpr (mem_omegaPow.mpr ⟨le_rfl, Nat.one_le_pow _ _ hp.out.pos⟩)
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgz
  have hord : (orderOf (sigmaNat p (k + 1)) : ℤ) = p := by
    simp [orderOf_sigmaNat (Nat.succ_pos k)]
  have h1 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by exact_mod_cast hp.out.ne_zero)
  have h2 : z % (p : ℤ) < p := Int.emod_lt_of_pos z (by exact_mod_cast hp.out.pos)
  let m : ℕ := (z % (p : ℤ)).toNat
  have hzpow : sigmaNat p (k + 1) ^ z = sigmaNat p (k + 1) ^ m := by
    rw [← zpow_mod_orderOf, hord]; conv_lhs => rw [← Int.toNat_of_nonneg h1]
    exact zpow_natCast (sigmaNat p (k + 1)) m
  rw [hzpow] at hg1 ⊢
  have happ := pow_sigmaNat_apply hp.out.pos (Nat.succ_pos k) le_rfl (Nat.one_le_pow _ _ hp.out.pos)
    ⟨m, by omega⟩
  dsimp at happ; rw [happ, mem_omegaPow] at hg1
  have : 0 < p ^ k := Nat.pow_pos hp.out.pos
  have hm0 : m = 0 := by nlinarith [hg1.2]
  simp [hm0]

/-- `(⨆ i : Fin p, Q^{σ_{k+1}^i}) ⊔ ⟨σ_{k+1}⟩ = Q ⊔ ⟨σ_{k+1}⟩`. -/
theorem stepBase_sup_zpowers_sigmaNat_eq {p k : ℕ} [hp : Fact p.Prime]
    (Q : Subgroup (Equiv.Perm ℕ)) :
    (⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q) ⊔
      Subgroup.zpowers (sigmaNat p (k + 1)) = Q ⊔ Subgroup.zpowers (sigmaNat p (k + 1)) := by
  let F : Fin p → Subgroup (Equiv.Perm ℕ) :=
    fun i ↦ MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q
  refine le_antisymm (sup_le (iSup_le fun i ↦ ?_) le_sup_right) (sup_le ?_ le_sup_right)
  · have hmem : sigmaNat p (k + 1) ^ i.val ∈ Q ⊔ Subgroup.zpowers (sigmaNat p (k + 1)) :=
      Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers (sigmaNat p (k + 1))) i.val)
    exact Subgroup.conj_smul_le_of_le le_sup_left ⟨sigmaNat p (k + 1) ^ i.val, hmem⟩
  · let i0 : Fin p := ⟨0, hp.out.pos⟩
    have h0 : Q = F i0 := by simp [F, i0]
    exact (h0.le.trans (le_iSup F i0)).trans le_sup_left

/-- Conjugation action of `⟨σ_{k+1}⟩` on `∏_{i : Fin p} Q^{σ_{k+1}^i}`. -/
noncomputable def sylowStepSemidirectAct {p k : ℕ} [Fact p.Prime] {Q : Subgroup (Equiv.Perm ℕ)}
    (hQ : Q ≤ symSubgroup (omegaPow p k : Set ℕ)) :
    ↥(Subgroup.zpowers (sigmaNat p (k + 1))) →*
      MulAut ((i : Fin p) → ↥(MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q)) :=
  let H := ⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q
  MonoidHom.comp (MulAut.congr (sylowStepBaseMulEquiv hQ).symm).toMonoidHom <|
    H.normalizerMonoidHom.comp (Subgroup.inclusion (zpowers_sigmaNat_le_normalizer_stepBase Q))

/-- General semidirect-product isomorphism
`(∏_{i : Fin p} Q^{σ_{k+1}^i}) ⋊ ⟨σ_{k+1}⟩ ≃* Q ⊔ ⟨σ_{k+1}⟩` for any `Q ≤ S_{Ω_k}`. -/
noncomputable def sylowStepSemidirectMulEquiv {p k : ℕ} [Fact p.Prime]
    {Q : Subgroup (Equiv.Perm ℕ)} (hQ : Q ≤ symSubgroup (omegaPow p k : Set ℕ)) :
    (((i : Fin p) → ↥(MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q))
      ⋊[sylowStepSemidirectAct hQ] ↥(Subgroup.zpowers (sigmaNat p (k + 1)))) ≃*
      ↥(Q ⊔ Subgroup.zpowers (sigmaNat p (k + 1))) := by
  let H : Subgroup (Equiv.Perm ℕ) := ⨆ i : Fin p, MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q
  let K : Subgroup (Equiv.Perm ℕ) := Subgroup.zpowers (sigmaNat p (k + 1))
  have hnorm : K ≤ Subgroup.normalizer (H : Set (Equiv.Perm ℕ)) :=
    zpowers_sigmaNat_le_normalizer_stepBase Q
  let hom := SemidirectProduct.monoidHomSubgroup hnorm
  have hinj : Function.Injective hom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
    rw [MonoidHom.mem_ker, SemidirectProduct.monoidHomSubgroup_apply, mul_eq_one_iff_eq_inv] at hx
    have hdisj : Disjoint H K := disjoint_stepBase_zpowers_sigmaNat hQ
    have h1 : (x.left : Equiv.Perm ℕ) = 1 :=
      Subgroup.disjoint_def.mp hdisj x.left.2 (hx ▸ K.inv_mem x.right.2)
    have h2 : (x.right : Equiv.Perm ℕ) = 1 := inv_inj.mp (hx.symm.trans (h1.trans inv_one.symm))
    ext : 1 <;> exact Subtype.ext ‹_›
  have hsup : H ⊔ K = Q ⊔ K := stepBase_sup_zpowers_sigmaNat_eq Q
  have hrange : hom.range = Q ⊔ K := hsup ▸ le_antisymm
    (fun _ ⟨x, hx⟩ ↦ hx ▸ Subgroup.mul_mem_sup x.left.2 x.right.2)
    (sup_le (fun a ha ↦ ⟨SemidirectProduct.inl ⟨a, ha⟩, by simp [hom]⟩)
      fun b hb ↦ ⟨SemidirectProduct.inr ⟨b, hb⟩, by simp [hom]⟩)
  let eSub : (↥H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion hnorm)] ↥K) ≃* ↥(Q ⊔ K) :=
    (MulEquiv.ofBijective hom.rangeRestrict
      ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), hom.rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hrange)
  refine (SemidirectProduct.congr (sylowStepBaseMulEquiv hQ) (MulEquiv.refl ↥K) fun g ↦ ?_).trans
    eSub
  exact MulEquiv.ext fun x ↦ by simp [sylowStepSemidirectAct, H]

@[simp] theorem coe_sylowStepSemidirectMulEquiv_apply {p k : ℕ} [Fact p.Prime]
    {Q : Subgroup (Equiv.Perm ℕ)} (hQ : Q ≤ symSubgroup (omegaPow p k : Set ℕ))
    (x : ((i : Fin p) → ↥(MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q))
      ⋊[sylowStepSemidirectAct hQ] ↥(Subgroup.zpowers (sigmaNat p (k + 1)))) :
    (sylowStepSemidirectMulEquiv hQ x : Equiv.Perm ℕ) =
      (sylowStepBaseMulEquiv hQ x.left : Equiv.Perm ℕ) * (x.right : Equiv.Perm ℕ) := by rfl

/-- Cardinality formula `|Q ⊔ ⟨σ_{k+1}⟩| = |Q| ^ p * p` for any `Q ≤ S_{Ω_k}`. -/
theorem natCard_sup_zpowers_sigmaNat {p k : ℕ} [Fact p.Prime] {Q : Subgroup (Equiv.Perm ℕ)}
    (hQ : Q ≤ symSubgroup (omegaPow p k : Set ℕ)) :
    Nat.card ↥(Q ⊔ Subgroup.zpowers (sigmaNat p (k + 1))) = Nat.card Q ^ p * p := by
  rw [← Nat.card_congr (sylowStepSemidirectMulEquiv hQ).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_pi]
  have hblock : ∀ i : Fin p,
      Nat.card ↥(MulAut.conj (sigmaNat p (k + 1) ^ i.val) • Q) = Nat.card Q := fun i ↦
    Nat.card_congr (Subgroup.equivSMul (MulAut.conj (sigmaNat p (k + 1) ^ i.val)) Q).symm.toEquiv
  simp only [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_zpowers,
    orderOf_sigmaNat (Nat.succ_pos k)]

/-- Inductive Sylow wreath step: if `Q ∈ \mathrm{Syl}_p(S_{Ω_k})`, then
`⟨Q, σ_{k+1}⟩ ∈ \mathrm{Syl}_p(S_{Ω_{k+1}})`. -/
noncomputable def sylowStepNat {p k : ℕ} [hp : Fact p.Prime]
    (Q : Sylow p (symSubgroup (omegaPow p k : Set ℕ))) :
    Sylow p (symSubgroup (omegaPow p (k + 1) : Set ℕ)) :=
  let Qnat : Subgroup (Equiv.Perm ℕ) :=
    (Q : Subgroup (symSubgroup (omegaPow p k : Set ℕ))).map (symSubgroup _).subtype
  have hQle : Qnat ≤ symSubgroup (omegaPow p k : Set ℕ) := fun _ ⟨g, _, hg⟩ ↦ hg ▸ g.2
  have hsup_le : Qnat ⊔ Subgroup.zpowers (sigmaNat p (k + 1)) ≤
      symSubgroup (omegaPow p (k + 1) : Set ℕ) :=
    sup_le (hQle.trans (symSubgroup_mono (Finset.coe_subset.mpr (omegaPow_mono hp.out.pos
      (Nat.le_succ k))))) (Subgroup.zpowers_le.mpr (sigmaNat_mem_symSubgroup p (k + 1)))
  Sylow.ofCard
    ((Qnat ⊔ Subgroup.zpowers (sigmaNat p (k + 1))).subgroupOf
      (symSubgroup (omegaPow p (k + 1) : Set ℕ))) <| by
    have eQ : (Q : Subgroup (symSubgroup (omegaPow p k : Set ℕ))) ≃* Qnat :=
      (Q : Subgroup (symSubgroup (omegaPow p k : Set ℕ))).equivMapOfInjective
        (symSubgroup (omegaPow p k : Set ℕ)).subtype Subtype.val_injective
    have hcardQ : Nat.card Qnat = p ^ ((p ^ k - 1) / (p - 1)) := by
      rw [← Nat.card_congr eQ.toEquiv, Q.card_eq_multiplicity, natCard_symSubgroup,
        card_omegaPow, factorization_factorial_prime_pow hp.out]
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsup_le).toEquiv,
      natCard_sup_zpowers_sigmaNat hQle, hcardQ, ← pow_mul, ← pow_succ, mul_comm _ p,
      ← geom_div_succ hp.out.one_lt k, natCard_symSubgroup, card_omegaPow,
      factorization_factorial_prime_pow hp.out]

@[simp] theorem coe_sylowStepNat {p k : ℕ} [Fact p.Prime]
    (Q : Sylow p (symSubgroup (omegaPow p k : Set ℕ))) :
    (sylowStepNat Q : Subgroup (symSubgroup (omegaPow p (k + 1) : Set ℕ))) =
      (((Q : Subgroup (symSubgroup (omegaPow p k : Set ℕ))).map (symSubgroup _).subtype ⊔
        Subgroup.zpowers (sigmaNat p (k + 1))).subgroupOf
          (symSubgroup (omegaPow p (k + 1) : Set ℕ))) := by rfl

@[simp] theorem mem_sylowStepNat {p k : ℕ} [Fact p.Prime]
    (Q : Sylow p (symSubgroup (omegaPow p k : Set ℕ)))
    {g : symSubgroup (omegaPow p (k + 1) : Set ℕ)} :
    g ∈ sylowStepNat Q ↔
      (g : Equiv.Perm ℕ) ∈
        (Q : Subgroup (symSubgroup (omegaPow p k : Set ℕ))).map (symSubgroup _).subtype ⊔
          Subgroup.zpowers (sigmaNat p (k + 1)) := by rfl

/-- Direct-product isomorphism between `∏_{i : Fin p} P_{k-1}^{σ_k^i}` and the internal join
`⨆ i : Fin p, P_{k-1}^{σ_k^i}` for `0 < k`. -/
noncomputable def subgroupPkBaseMulEquiv {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    ((i : Fin p) → ↥(MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1))) ≃*
      ↥(⨆ i : Fin p, MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1)) :=
  piBlockMulEquiv (conj_subgroupPkNat_le_symSubgroup hk)

@[simp] theorem coe_subgroupPkBaseMulEquiv_mulSingle {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (i : Fin p) (x : ↥(MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1))) :
    (subgroupPkBaseMulEquiv hk (Pi.mulSingle i x) : Equiv.Perm ℕ) = x :=
  coe_piBlockMulEquiv_mulSingle (conj_subgroupPkNat_le_symSubgroup hk) i x

/-- The cyclic subgroup `⟨σ_k⟩` normalizes the base subgroup `⨆ i : Fin p, P_{k-1}^{σ_k^i}`. -/
theorem zpowers_sigmaNat_le_normalizer_base {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    Subgroup.zpowers (sigmaNat p k) ≤ Subgroup.normalizer
      (((⨆ i : Fin p, MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1) :
        Subgroup (Equiv.Perm ℕ)) : Set (Equiv.Perm ℕ))) := by
  simpa [Nat.sub_add_cancel hk] using
    zpowers_sigmaNat_le_normalizer_stepBase (p := p) (k := k - 1) (subgroupPkNat p (k - 1))

/-- For `0 < k`, the base subgroup `⨆ i : Fin p, P_{k-1}^{σ_k^i}` and `⟨σ_k⟩` are disjoint. -/
theorem disjoint_base_zpowers_sigmaNat {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    Disjoint (⨆ i : Fin p, MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1))
      (Subgroup.zpowers (sigmaNat p k)) := by
  simpa [Nat.sub_add_cancel hk] using
    disjoint_stepBase_zpowers_sigmaNat (p := p) (k := k - 1)
      (subgroupPkNat_le_symSubgroup p (k - 1))

/-- For `0 < k`, `P_k` is generated by `⨆ i : Fin p, P_{k-1}^{σ_k^i}` and `⟨σ_k⟩`. -/
theorem base_sup_zpowers_sigmaNat_eq_subgroupPkNat {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    (⨆ i : Fin p, MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1)) ⊔
      Subgroup.zpowers (sigmaNat p k) = subgroupPkNat p k := by
  have h := stepBase_sup_zpowers_sigmaNat_eq (p := p) (k := k - 1) (subgroupPkNat p (k - 1))
  rw [Nat.sub_add_cancel hk] at h
  exact h.trans <| by
    conv_rhs => rw [← Nat.sub_add_cancel hk, subgroupPkNat_succ, Nat.sub_add_cancel hk]

/-- The conjugation action of `⟨σ_k⟩` on `∏_{i : Fin p} P_{k-1}^{σ_k^i}`. -/
noncomputable def subgroupPkSemidirectAct {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    ↥(Subgroup.zpowers (sigmaNat p k)) →*
      MulAut ((i : Fin p) → ↥(MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1))) :=
  let H := ⨆ i : Fin p, MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1)
  MonoidHom.comp (MulAut.congr (subgroupPkBaseMulEquiv hk).symm).toMonoidHom <|
    H.normalizerMonoidHom.comp (Subgroup.inclusion (zpowers_sigmaNat_le_normalizer_base hk))

/-- External semidirect product isomorphism
`(∏_{i : Fin p} P_{k-1}^{σ_k^i}) ⋊ ⟨σ_k⟩ ≃* P_k` for `0 < k`. -/
noncomputable def subgroupPkSemidirectMulEquiv {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    (((i : Fin p) → ↥(MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1)))
      ⋊[subgroupPkSemidirectAct hk] ↥(Subgroup.zpowers (sigmaNat p k))) ≃*
      ↥(subgroupPkNat p k) := by
  let H : Subgroup (Equiv.Perm ℕ) :=
    ⨆ i : Fin p, MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1)
  let K : Subgroup (Equiv.Perm ℕ) := Subgroup.zpowers (sigmaNat p k)
  have hnorm : K ≤ Subgroup.normalizer (H : Set (Equiv.Perm ℕ)) :=
    zpowers_sigmaNat_le_normalizer_base hk
  let hom := SemidirectProduct.monoidHomSubgroup hnorm
  have hinj : Function.Injective hom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
    rw [MonoidHom.mem_ker, SemidirectProduct.monoidHomSubgroup_apply, mul_eq_one_iff_eq_inv] at hx
    have hdisj : Disjoint H K := disjoint_base_zpowers_sigmaNat (p := p) hk
    have h1 : (x.left : Equiv.Perm ℕ) = 1 :=
      Subgroup.disjoint_def.mp hdisj x.left.2 (hx ▸ K.inv_mem x.right.2)
    have h2 : (x.right : Equiv.Perm ℕ) = 1 := inv_inj.mp (hx.symm.trans (h1.trans inv_one.symm))
    ext : 1 <;> exact Subtype.ext ‹_›
  have hsup : H ⊔ K = subgroupPkNat p k :=
    base_sup_zpowers_sigmaNat_eq_subgroupPkNat (p := p) hk
  have hrange : hom.range = subgroupPkNat p k := hsup ▸ le_antisymm
    (fun _ ⟨x, hx⟩ ↦ hx ▸ Subgroup.mul_mem_sup x.left.2 x.right.2)
    (sup_le (fun a ha ↦ ⟨SemidirectProduct.inl ⟨a, ha⟩, by simp [hom]⟩)
      fun b hb ↦ ⟨SemidirectProduct.inr ⟨b, hb⟩, by simp [hom]⟩)
  let eSub : (↥H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion hnorm)] ↥K) ≃*
      ↥(subgroupPkNat p k) :=
    (MulEquiv.ofBijective hom.rangeRestrict
      ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), hom.rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hrange)
  refine (SemidirectProduct.congr (subgroupPkBaseMulEquiv hk) (MulEquiv.refl ↥K) fun g ↦ ?_).trans
    eSub
  exact MulEquiv.ext fun x ↦ by simp [subgroupPkSemidirectAct, H]

@[simp] theorem coe_subgroupPkSemidirectMulEquiv_apply {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (x : ((i : Fin p) → ↥(MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1)))
      ⋊[subgroupPkSemidirectAct hk] ↥(Subgroup.zpowers (sigmaNat p k))) :
    (subgroupPkSemidirectMulEquiv hk x : Equiv.Perm ℕ) =
      (subgroupPkBaseMulEquiv hk x.left : Equiv.Perm ℕ) * (x.right : Equiv.Perm ℕ) := by rfl

/-- The cardinality of `P_k` is `p ^ ((p ^ k - 1) / (p - 1))`. -/
theorem natCard_subgroupPkNat (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    Nat.card (subgroupPkNat p k) = p ^ ((p ^ k - 1) / (p - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [subgroupPkNat_succ, natCard_sup_zpowers_sigmaNat (subgroupPkNat_le_symSubgroup p k), ih,
      ← pow_mul, ← pow_succ, mul_comm _ p, ← geom_div_succ hp.out.one_lt k]

theorem natCard_subgroupPk (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (subgroupPk p k) = p ^ ((p ^ k - 1) / (p - 1)) :=
  (Nat.card_congr (subgroupPkMulEquiv p k).toEquiv).trans (natCard_subgroupPkNat p k)

/-- `P_k` as a Sylow `p`-subgroup of `symSubgroup (Ω_k : Set ℕ)`. -/
noncomputable def sylowPkNat (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    Sylow p (symSubgroup (omegaPow p k : Set ℕ)) :=
  Sylow.ofCard ((subgroupPkNat p k).subgroupOf (symSubgroup (omegaPow p k : Set ℕ))) <| by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (subgroupPkNat_le_symSubgroup p k)).toEquiv,
      natCard_subgroupPkNat, natCard_symSubgroup, card_omegaPow,
      factorization_factorial_prime_pow hp.out]
@[simp] theorem coe_sylowPkNat (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (sylowPkNat p k : Subgroup (symSubgroup (omegaPow p k : Set ℕ))) =
      (subgroupPkNat p k).subgroupOf (symSubgroup (omegaPow p k : Set ℕ)) := by rfl
@[simp] theorem mem_sylowPkNat {p : ℕ} [Fact p.Prime] {k : ℕ}
    {g : symSubgroup (omegaPow p k : Set ℕ)} :
    g ∈ sylowPkNat p k ↔ (g : Equiv.Perm ℕ) ∈ subgroupPkNat p k := by rfl

/-- `P_k` as a Sylow `p`-subgroup of `Perm (omegaPow p k)`. -/
noncomputable def sylowPk (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    Sylow p (Equiv.Perm (omegaPow p k)) :=
  Sylow.ofCard (subgroupPk p k) <| by
    rw [natCard_subgroupPk, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe,
      card_omegaPow, factorization_factorial_prime_pow hp.out]
@[simp] theorem coe_sylowPk (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (sylowPk p k : Subgroup (Equiv.Perm (omegaPow p k))) = subgroupPk p k := by rfl
@[simp] theorem mem_sylowPk {p : ℕ} [Fact p.Prime] {k : ℕ} {f : Equiv.Perm (omegaPow p k)} :
    f ∈ sylowPk p k ↔ f ∈ subgroupPk p k := by rfl

/-- For `0 < k` and `i : Fin p`, `P_{k-1}^{σ_k^i}` is a Sylow `p`-subgroup of
`symSubgroup (Ω_{k-1, i} : Set ℕ)`. -/
noncomputable def sylowPkBlockNat {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) (i : Fin p) :
    Sylow p (symSubgroup (omegaBlock p (k - 1) i : Set ℕ)) :=
  Sylow.ofCard ((MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1)).subgroupOf
      (symSubgroup (omegaBlock p (k - 1) i : Set ℕ))) <| by
    have e₁ := Subgroup.subgroupOfEquivOfLe (conj_subgroupPkNat_le_symSubgroup hk i)
    have e₂ := Subgroup.equivSMul (MulAut.conj (sigmaNat p k ^ i.val)) (subgroupPkNat p (k - 1))
    rw [Nat.card_congr e₁.toEquiv, Nat.card_congr e₂.symm.toEquiv, natCard_subgroupPkNat,
      natCard_symSubgroup, card_omegaBlock, factorization_factorial_prime_pow hp.out]
@[simp] theorem coe_sylowPkBlockNat {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (i : Fin p) :
    (sylowPkBlockNat hk i : Subgroup (symSubgroup (omegaBlock p (k - 1) i : Set ℕ))) =
      (MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1)).subgroupOf
        (symSubgroup (omegaBlock p (k - 1) i : Set ℕ)) := by rfl
@[simp] theorem mem_sylowPkBlockNat {p k : ℕ} [Fact p.Prime] {hk : 0 < k} {i : Fin p}
    {g : symSubgroup (omegaBlock p (k - 1) i : Set ℕ)} :
    g ∈ sylowPkBlockNat hk i ↔
      (g : Equiv.Perm ℕ) ∈ MulAut.conj (sigmaNat p k ^ i.val) • subgroupPkNat p (k - 1) := by rfl

/-- For `0 < k` and `i : Fin p`, `P_{k-1}^{σ_k^i}` transported to `Perm (omegaBlock p (k - 1) i)`
is a Sylow `p`-subgroup. -/
noncomputable def sylowPkBlock {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) (i : Fin p) :
    Sylow p (Equiv.Perm (omegaBlock p (k - 1) i)) :=
  Sylow.ofCard (subgroupPkBlock p (k - 1) i) <| by
    have e₁ : subgroupPkBlock p (k - 1) i ≃* subgroupPkBlockNat p (k - 1) i :=
      (MulEquiv.subgroupCongr (subgroupPkBlock_def p (k - 1) i)).trans <|
        comapOfSubtypeMulEquiv (by
          rw [← subgroupPkBlock_def]; exact map_ofSubtype_subgroupPkBlock (p := p) (k - 1) i)
    have e₂ := Subgroup.equivSMul (MulAut.conj (sigmaNat p k ^ i.val)) (subgroupPkNat p (k - 1))
    rw [Nat.card_congr e₁.toEquiv, subgroupPkBlockNat_sub_one hk i, Nat.card_congr e₂.symm.toEquiv,
      natCard_subgroupPkNat, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe,
      card_omegaBlock, factorization_factorial_prime_pow hp.out]
@[simp] theorem coe_sylowPkBlock {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (i : Fin p) :
    (sylowPkBlock hk i : Subgroup (Equiv.Perm (omegaBlock p (k - 1) i))) =
      subgroupPkBlock p (k - 1) i := by rfl

/-! ### Point-stabilizer Sylow subgroup `Q_k ∈ \mathrm{Syl}_p(S_{Ω_k \ {1}})` -/

/-- `Q_k` is a subgroup of `P_k` for every `k : ℕ`. -/
theorem subgroupQkNat_le_subgroupPkNat (p k : ℕ) : subgroupQkNat p k ≤ subgroupPkNat p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [subgroupQkNat_succ]
    refine sup_le (ih.trans (subgroupPkNat_mono (Nat.le_succ k))) (iSup₂_le fun i _ ↦ ?_)
    rw [← subgroupPkBlockNat_def]; exact subgroupPkBlockNat_le_subgroupPkNat_succ p k i

/-- `Q_k` fixes every point outside `Ω_k \ {1}` (`= (omegaPow p k).erase 1`). -/
theorem subgroupQkNat_le_symSubgroup_sdiff (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    subgroupQkNat p k ≤ symSubgroup (((omegaPow p k).erase 1 : Finset ℕ) : Set ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [subgroupQkNat_succ]
    refine sup_le ?_ (iSup₂_le fun i hi ↦ ?_)
    · exact ih.trans (symSubgroup_mono (Finset.coe_subset.mpr
        (Finset.erase_subset_erase 1 (omegaPow_mono hp.out.pos (Nat.le_succ k)))))
    · rw [← subgroupPkBlockNat_def]
      refine (subgroupPkBlockNat_le_symSubgroup k i).trans
        (symSubgroup_mono (Finset.coe_subset.mpr fun x hx ↦ Finset.mem_erase.mpr ?_))
      have hpos : 0 < i.val * p ^ k := Nat.mul_pos hi (Nat.pow_pos hp.out.pos)
      exact ⟨by rw [mem_omegaBlock] at hx; omega, omegaBlock_subset_omegaPow_succ p k i hx⟩

@[simp] theorem map_ofSubtype_subgroupQk (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (subgroupQk p k).map Equiv.Perm.ofSubtype = subgroupQkNat p k := by
  rw [subgroupQk_def]
  exact Subgroup.map_comap_eq_self ((range_ofSubtype_eq_symSubgroup ((omegaPow p k).erase 1)).symm ▸
    subgroupQkNat_le_symSubgroup_sdiff p k)

private theorem le_div_pow_sub_one {p : ℕ} (hp : 1 < p) : ∀ k : ℕ, k ≤ (p ^ k - 1) / (p - 1)
  | 0 => by simp
  | k + 1 => by have := le_div_pow_sub_one hp k; rw [geom_div_succ hp k]; nlinarith

/-- For `0 < k`, `|Q_k| = p ^ ((p ^ k - 1) / (p - 1) - k)`. -/
theorem natCard_subgroupQkNat {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) :
    Nat.card (subgroupQkNat p k) = p ^ ((p ^ k - 1) / (p - 1) - k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [Nat.div_self (Nat.sub_pos_of_lt hp.out.one_lt)]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let F : Fin p → Subgroup (Equiv.Perm ℕ) := fun i ↦
        if i.val = 0 then subgroupQkNat p k
        else MulAut.conj (sigmaNat p (k + 1) ^ i.val) • subgroupPkNat p k
      have hF : ∀ i : Fin p, F i ≤ symSubgroup (omegaBlock p k i : Set ℕ) := fun i ↦ by
        refine (?_ : F i ≤ subgroupPkBlockNat p k i).trans (subgroupPkBlockNat_le_symSubgroup k i)
        rw [subgroupPkBlockNat_def]; dsimp [F]; split_ifs with hi0
        · have hi : i = ⟨0, hp.out.pos⟩ := Fin.ext hi0
          rw [hi]; simpa using subgroupQkNat_le_subgroupPkNat p k
        · exact le_rfl
      have hsup : (⨆ i : Fin p, F i) = subgroupQkNat p (k + 1) := by
        rw [subgroupQkNat_succ]
        refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le ?_ (iSup₂_le fun i hi ↦ ?_))
        · dsimp [F]; split_ifs with hi0
          · exact le_sup_left
          · exact (le_iSup₂ (f := fun (j : Fin p) (_ : 0 < j.val) ↦
              MulAut.conj (sigmaNat p (k + 1) ^ j.val) • subgroupPkNat p k)
              i (Nat.pos_of_ne_zero hi0)).trans le_sup_right
        · exact (show subgroupQkNat p k = F ⟨0, hp.out.pos⟩ by simp [F]).le.trans
            (le_iSup F ⟨0, hp.out.pos⟩)
        · have hiF : MulAut.conj (sigmaNat p (k + 1) ^ i.val) • subgroupPkNat p k = F i :=
            (ite_eq_right_iff.mpr fun h ↦ (hi.ne' h).elim).symm
          exact hiF.le.trans (le_iSup F i)
      let eQ := (piBlockMulEquiv hF).trans (MulEquiv.subgroupCongr hsup)
      rw [← Nat.card_congr eQ.toEquiv, Nat.card_pi]
      let i0 : Fin p := ⟨0, hp.out.pos⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hF0 : Nat.card ↥(F i0) = Nat.card (subgroupQkNat p k) := by simp [F, i0]
      have hFi : ∀ i ∈ Finset.univ.erase i0, Nat.card ↥(F i) = Nat.card (subgroupPkNat p k) :=
        fun i hi ↦ by
          have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          rw [show F i = MulAut.conj (sigmaNat p (k + 1) ^ i.val) • subgroupPkNat p k from
            ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
          exact Nat.card_congr (Subgroup.equivSMul
            (MulAut.conj (sigmaNat p (k + 1) ^ i.val)) (subgroupPkNat p k)).symm.toEquiv
      rw [hF0, Finset.prod_congr rfl hFi, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        ih hkpos, natCard_subgroupPkNat, ← pow_mul, ← pow_add]
      congr 1
      let d := (p ^ k - 1) / (p - 1)
      have hstep : (p ^ (k + 1) - 1) / (p - 1) = p * d + 1 := geom_div_succ hp.out.one_lt k
      have hkle : k ≤ d := le_div_pow_sub_one hp.out.one_lt k
      have hp_mul : d * (p - 1) + d = p * d := by
        calc d * (p - 1) + d = ((p - 1) + 1) * d := by ring
          _ = p * d := by rw [Nat.sub_add_cancel hp.out.pos]
      change (d - k) + d * (p - 1) = (p ^ (k + 1) - 1) / (p - 1) - (k + 1); omega

/-- For `0 < k` (in particular for `1 < k`), `Q_k` is a Sylow `p`-subgroup of
`symSubgroup ((Ω_k \ {1}) : Set ℕ)`. -/
noncomputable def sylowQkNat {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) :
    Sylow p (symSubgroup (((omegaPow p k).erase 1 : Finset ℕ) : Set ℕ)) :=
  Sylow.ofCard ((subgroupQkNat p k).subgroupOf
      (symSubgroup (((omegaPow p k).erase 1 : Finset ℕ) : Set ℕ))) <| by
    have h1mem : 1 ∈ omegaPow p k := mem_omegaPow.mpr ⟨le_rfl, Nat.one_le_pow _ _ hp.out.pos⟩
    have e₁ := Subgroup.subgroupOfEquivOfLe (subgroupQkNat_le_symSubgroup_sdiff p k)
    rw [Nat.card_congr e₁.toEquiv, natCard_subgroupQkNat hk, natCard_symSubgroup,
      Finset.card_erase_of_mem h1mem, card_omegaPow,
      factorization_factorial_prime_pow_sub_one_eq hp.out]
@[simp] theorem coe_sylowQkNat {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    (sylowQkNat (p := p) hk :
        Subgroup (symSubgroup (((omegaPow p k).erase 1 : Finset ℕ) : Set ℕ))) =
      (subgroupQkNat p k).subgroupOf
        (symSubgroup (((omegaPow p k).erase 1 : Finset ℕ) : Set ℕ)) := by rfl
@[simp] theorem mem_sylowQkNat {p k : ℕ} [Fact p.Prime] {hk : 0 < k}
    {g : symSubgroup (((omegaPow p k).erase 1 : Finset ℕ) : Set ℕ)} :
    g ∈ sylowQkNat hk ↔ (g : Equiv.Perm ℕ) ∈ subgroupQkNat p k := by rfl

/-- For `0 < k` (in particular for `1 < k`), `Q_k` transported to `Perm ((omegaPow p k).erase 1)`
is a Sylow `p`-subgroup. -/
noncomputable def sylowQk {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) :
    Sylow p (Equiv.Perm ((omegaPow p k).erase 1)) :=
  Sylow.ofCard (subgroupQk p k) <| by
    have h1mem : 1 ∈ omegaPow p k := mem_omegaPow.mpr ⟨le_rfl, Nat.one_le_pow _ _ hp.out.pos⟩
    have e₁ : subgroupQk p k ≃* subgroupQkNat p k :=
      (MulEquiv.subgroupCongr (subgroupQk_def p k)).trans <|
        comapOfSubtypeMulEquiv (by rw [← subgroupQk_def]; exact map_ofSubtype_subgroupQk p k)
    rw [Nat.card_congr e₁.toEquiv, natCard_subgroupQkNat hk, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_coe, Finset.card_erase_of_mem h1mem, card_omegaPow,
      factorization_factorial_prime_pow_sub_one_eq hp.out]
@[simp] theorem coe_sylowQk {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    (sylowQk (p := p) hk : Subgroup (Equiv.Perm ((omegaPow p k).erase 1))) = subgroupQk p k := by
  rfl
@[simp] theorem mem_sylowQk {p k : ℕ} [Fact p.Prime] {hk : 0 < k}
    {f : Equiv.Perm ((omegaPow p k).erase 1)} : f ∈ sylowQk hk ↔ f ∈ subgroupQk p k := by rfl

/-! ### Direct-product Sylow `p`-subgroups of `S_n` -/

/-- If `|Ω| = n`, `Ω' ⊆ Ω` has cardinality `p^k`, and the base-`p` expansion
`n = ∑_{i=0}^m a_i p^i` (`0 ≤ a_i < p`, `k ≤ m`) has `a_k ≠ 0`, then for any
`P ∈ \mathrm{Syl}_p(Perm Ω')` and `Q ∈ \mathrm{Syl}_p(Perm (Ω \ Ω'))`, the product `P × Q`
embedded via `Equiv.Perm.subtypeCongrHom` is a Sylow `p`-subgroup of `Perm Ω`. -/
noncomputable def sylowProdSubtypeCongr {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p k m n : ℕ} [hp : Fact p.Prime] (hcard : Fintype.card Ω = n) (Ω' : Finset Ω)
    (hΩ' : Ω'.card = p ^ k) (a : ℕ → ℕ) (hkm : k ≤ m) (ha : ∀ i ≤ m, a i < p)
    (hak : a k ≠ 0) (hn : n = ∑ i ∈ Finset.range (m + 1), a i * p ^ i)
    (P : Sylow p (Equiv.Perm Ω')) (Q : Sylow p (Equiv.Perm {x : Ω // x ∉ Ω'})) :
    Sylow p (Equiv.Perm Ω) :=
  Sylow.ofCard
    (((P : Subgroup (Equiv.Perm Ω')).prod (Q : Subgroup (Equiv.Perm {x : Ω // x ∉ Ω'}))).map
      (Equiv.Perm.subtypeCongrHom (· ∈ Ω'))) <| by
    let emb := Equiv.Perm.subtypeCongrHom (· ∈ Ω')
    have hemb : Function.Injective emb := Equiv.Perm.subtypeCongrHom_injective (· ∈ Ω')
    let eProd := Subgroup.prodEquiv (P : Subgroup (Equiv.Perm Ω'))
      (Q : Subgroup (Equiv.Perm {x : Ω // x ∉ Ω'}))
    have hcard_map : Nat.card (((P : Subgroup _).prod (Q : Subgroup _)).map emb) =
        Nat.card P * Nat.card Q := by
      rw [← Nat.card_congr (((P : Subgroup _).prod (Q : Subgroup _)).equivMapOfInjective
        emb hemb).toEquiv, Nat.card_congr eProd.toEquiv, Nat.card_prod]
    have hcompl : Fintype.card {x : Ω // x ∉ Ω'} = n - p ^ k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hΩ']
    let a' : ℕ → ℕ := fun i ↦ if i = k then a k - 1 else a i
    have ha' : ∀ i ≤ m, a' i < p := fun i hi ↦ by
      dsimp [a']; split_ifs; exacts [(Nat.sub_le _ _).trans_lt (ha k hkm), ha i hi]
    have hsum_add : ∑ i ∈ Finset.range (m + 1), a' i * p ^ i + p ^ k = n := by
      have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      rw [hn, ← Finset.sum_erase_add _ _ hk_mem,
        ← Finset.sum_erase_add (Finset.range (m + 1)) (fun i ↦ a i * p ^ i) hk_mem]
      have hrest : ∑ x ∈ (Finset.range (m + 1)).erase k, a' x * p ^ x =
          ∑ x ∈ (Finset.range (m + 1)).erase k, a x * p ^ x :=
        Finset.sum_congr rfl fun i hi ↦ by simp [a', (Finset.mem_erase.mp hi).1]
      rw [hrest, add_assoc]; congr 1; simp only [a', ↓reduceIte]
      calc (a k - 1) * p ^ k + p ^ k = (a k - 1 + 1) * p ^ k := by ring
        _ = a k * p ^ k := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hak)]
    have hn' : n - p ^ k = ∑ i ∈ Finset.range (m + 1), a' i * p ^ i := by omega
    have hv_sum : (p ^ k - 1) / (p - 1) + (n - p ^ k).factorial.factorization p =
        n.factorial.factorization p := by
      rw [factorization_factorial_eq_sum_geom hp.out a' ha' hn',
        factorization_factorial_eq_sum_geom hp.out a ha hn]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [pow_zero, Nat.sub_self, Nat.zero_div, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
        simp [a', hi0]
      · have hk_icc : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hkm⟩
        rw [← Finset.sum_erase_add _ _ hk_icc,
          ← Finset.sum_erase_add (Finset.Icc 1 m) (fun i ↦ a i * ((p ^ i - 1) / (p - 1))) hk_icc]
        have hrest : ∑ x ∈ (Finset.Icc 1 m).erase k, a' x * ((p ^ x - 1) / (p - 1)) =
            ∑ x ∈ (Finset.Icc 1 m).erase k, a x * ((p ^ x - 1) / (p - 1)) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [a', (Finset.mem_erase.mp hi).1]
        rw [hrest]; simp only [a', ↓reduceIte]
        have heq_k : (p ^ k - 1) / (p - 1) + (a k - 1) * ((p ^ k - 1) / (p - 1)) =
            a k * ((p ^ k - 1) / (p - 1)) := by
          calc (p ^ k - 1) / (p - 1) + (a k - 1) * ((p ^ k - 1) / (p - 1)) =
              (1 + (a k - 1)) * ((p ^ k - 1) / (p - 1)) := by ring
            _ = a k * ((p ^ k - 1) / (p - 1)) := by
              rw [add_comm, Nat.sub_add_cancel (Nat.pos_of_ne_zero hak)]
        omega
    rw [hcard_map, P.card_eq_multiplicity, Q.card_eq_multiplicity, ← pow_add]; congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe, hΩ',
      factorization_factorial_prime_pow hp.out, Nat.card_eq_fintype_card, Fintype.card_perm,
      hcompl, hv_sum, Nat.card_eq_fintype_card, Fintype.card_perm, hcard]

@[simp] theorem coe_sylowProdSubtypeCongr {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p k m n : ℕ} [Fact p.Prime] (hcard : Fintype.card Ω = n) (Ω' : Finset Ω)
    (hΩ' : Ω'.card = p ^ k) (a : ℕ → ℕ) (hkm : k ≤ m) (ha : ∀ i ≤ m, a i < p)
    (hak : a k ≠ 0) (hn : n = ∑ i ∈ Finset.range (m + 1), a i * p ^ i)
    (P : Sylow p (Equiv.Perm Ω')) (Q : Sylow p (Equiv.Perm {x : Ω // x ∉ Ω'})) :
    (sylowProdSubtypeCongr hcard Ω' hΩ' a hkm ha hak hn P Q : Subgroup (Equiv.Perm Ω)) =
      ((P : Subgroup (Equiv.Perm Ω')).prod (Q : Subgroup (Equiv.Perm {x : Ω // x ∉ Ω'}))).map
        (Equiv.Perm.subtypeCongrHom (· ∈ Ω')) := by rfl

/-- Canonical isomorphism `P × Q ≃* sylowProdSubtypeCongr ...`. -/
noncomputable def sylowProdSubtypeCongrMulEquiv {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p k m n : ℕ} [Fact p.Prime] (hcard : Fintype.card Ω = n) (Ω' : Finset Ω)
    (hΩ' : Ω'.card = p ^ k) (a : ℕ → ℕ) (hkm : k ≤ m) (ha : ∀ i ≤ m, a i < p)
    (hak : a k ≠ 0) (hn : n = ∑ i ∈ Finset.range (m + 1), a i * p ^ i)
    (P : Sylow p (Equiv.Perm Ω')) (Q : Sylow p (Equiv.Perm {x : Ω // x ∉ Ω'})) :
    P × Q ≃* sylowProdSubtypeCongr hcard Ω' hΩ' a hkm ha hak hn P Q :=
  (Subgroup.prodEquiv (P : Subgroup (Equiv.Perm Ω'))
    (Q : Subgroup (Equiv.Perm {x : Ω // x ∉ Ω'}))).symm.trans <|
      ((P : Subgroup _).prod (Q : Subgroup _)).equivMapOfInjective
        (Equiv.Perm.subtypeCongrHom (· ∈ Ω')) (Equiv.Perm.subtypeCongrHom_injective (· ∈ Ω'))

private theorem ofDigits_eq_sum_range_getD (p : ℕ) :
    ∀ L : List ℕ, Nat.ofDigits p L = ∑ i ∈ Finset.range L.length, L.getD i 0 * p ^ i
  | [] => by simp
  | d :: tl => by
    rw [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ', add_comm,
      ofDigits_eq_sum_range_getD p tl, mul_comm p, Finset.sum_mul]
    simp only [pow_zero, mul_one, List.getD_cons_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [pow_succ, mul_assoc]

/-- Digit-free specialization of `sylowProdSubtypeCongr`: if `Ω' ⊆ Ω` has cardinality `p^k` and
`(Fintype.card Ω / p ^ k) % p ≠ 0`, then `P × Q` embeds as a Sylow `p`-subgroup of `Perm Ω`. -/
noncomputable def sylowProdSubtypeCongrOfModNeZero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p k : ℕ} [hp : Fact p.Prime] (Ω' : Finset Ω) (hΩ' : Ω'.card = p ^ k)
    (hmod : (Fintype.card Ω / p ^ k) % p ≠ 0)
    (P : Sylow p (Equiv.Perm Ω')) (Q : Sylow p (Equiv.Perm {x : Ω // x ∉ Ω'})) :
    Sylow p (Equiv.Perm Ω) :=
  let n : ℕ := Fintype.card Ω
  let m : ℕ := Nat.log p n
  let a : ℕ → ℕ := fun i ↦ (Nat.digits p n).getD i 0
  have hdiv_ne : n / p ^ k ≠ 0 := fun h0 ↦ hmod (by simp [n, h0])
  have hle : p ^ k ≤ n := Classical.byContradiction fun hlt ↦
    hdiv_ne (Nat.div_eq_of_lt (Nat.not_le.mp hlt))
  have hn0 : n ≠ 0 := by have := Nat.pow_pos (n := k) hp.out.pos; omega
  have hkm : k ≤ m := Nat.le_log_of_pow_le hp.out.one_lt hle
  have ha : ∀ i ≤ m, a i < p := fun i _ ↦ by
    dsimp [a]; rw [Nat.getD_digits n i hp.out.two_le]; exact Nat.mod_lt _ hp.out.pos
  have hak : a k ≠ 0 := by dsimp [a]; rw [Nat.getD_digits n k hp.out.two_le]; exact hmod
  have hn_eq : n = ∑ i ∈ Finset.range (m + 1), a i * p ^ i := by
    have hlen : (Nat.digits p n).length = m + 1 := Nat.length_digits p n hp.out.one_lt hn0
    rw [← hlen, ← ofDigits_eq_sum_range_getD p (Nat.digits p n), Nat.ofDigits_digits]
  sylowProdSubtypeCongr (n := n) rfl Ω' hΩ' a hkm ha hak hn_eq P Q

@[simp] theorem coe_sylowProdSubtypeCongrOfModNeZero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p k : ℕ} [Fact p.Prime] (Ω' : Finset Ω) (hΩ' : Ω'.card = p ^ k)
    (hmod : (Fintype.card Ω / p ^ k) % p ≠ 0)
    (P : Sylow p (Equiv.Perm Ω')) (Q : Sylow p (Equiv.Perm {x : Ω // x ∉ Ω'})) :
    (sylowProdSubtypeCongrOfModNeZero Ω' hΩ' hmod P Q : Subgroup (Equiv.Perm Ω)) =
      ((P : Subgroup (Equiv.Perm Ω')).prod (Q : Subgroup (Equiv.Perm {x : Ω // x ∉ Ω'}))).map
        (Equiv.Perm.subtypeCongrHom (· ∈ Ω')) := by rfl

/-- Leading base-`p` digit nonvanishing: for `0 < n` and prime `p`,
`(n / p ^ Nat.log p n) % p ≠ 0`. -/
theorem div_pow_log_mod_ne_zero {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (n / p ^ Nat.log p n) % p ≠ 0 := by
  have h1 : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn.ne'
  have h2 : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (pow_succ p _ ▸ h2))]
  exact (Nat.div_pos h1 (Nat.pow_pos hp.pos)).ne'

/-! ### Transitivity of Sylow `p`-subgroups of `S_{p^k}` -/

private theorem exists_mem_subgroupPkNat_apply_one_eq {p : ℕ} [hp : Fact p.Prime] :
    ∀ {k x : ℕ}, x ∈ omegaPow p k → ∃ g ∈ subgroupPkNat p k, g 1 = x
  | 0, x, hx => by
    rw [mem_omegaPow, pow_zero] at hx
    exact ⟨1, one_mem _, by dsimp; omega⟩
  | k + 1, x, hx => by
    rw [omegaPow_eq_biUnion_omegaBlock (p := p) (Nat.succ_pos k), Finset.mem_biUnion] at hx
    obtain ⟨i, -, hxi⟩ := hx
    rw [← image_pow_sigmaNat_omegaPow (p := p) (Nat.succ_pos k) i, Finset.mem_image] at hxi
    obtain ⟨x₀, hx₀, rfl⟩ := hxi
    obtain ⟨g₀, hg₀, rfl⟩ := exists_mem_subgroupPkNat_apply_one_eq hx₀
    exact ⟨sigmaNat p (k + 1) ^ i.val * g₀,
      mul_mem (pow_mem (sigmaNat_mem_subgroupPkNat le_rfl) i.val)
        (subgroupPkNat_mono (Nat.le_succ k) hg₀), rfl⟩

/-- `subgroupPkNat p k` acts transitively on `Ω_k`. -/
theorem exists_mem_subgroupPkNat_apply_eq {p k : ℕ} [Fact p.Prime] {x y : ℕ}
    (hx : x ∈ omegaPow p k) (hy : y ∈ omegaPow p k) :
    ∃ g ∈ subgroupPkNat p k, g x = y := by
  obtain ⟨gx, hgx, rfl⟩ := exists_mem_subgroupPkNat_apply_one_eq hx
  obtain ⟨gy, hgy, rfl⟩ := exists_mem_subgroupPkNat_apply_one_eq hy
  exact ⟨gy * gx⁻¹, mul_mem hgy (inv_mem hgx), by simp⟩

/-- `subgroupPk p k` acts transitively on `omegaPow p k`. -/
instance instIsPretransitiveSubgroupPk (p : ℕ) [Fact p.Prime] (k : ℕ) :
    MulAction.IsPretransitive (subgroupPk p k) (omegaPow p k) where
  exists_smul_eq x y := by
    obtain ⟨g, hg, hxy⟩ := exists_mem_subgroupPkNat_apply_eq x.2 y.2
    let f : Equiv.Perm (omegaPow p k) :=
      (symSubgroupEquiv (omegaPow p k)).symm ⟨g, subgroupPkNat_le_symSubgroup p k hg⟩
    have hf : f ∈ subgroupPk p k := by
      rw [mem_subgroupPk, ofSubtype_symSubgroupEquiv_symm]
      exact hg
    exact ⟨⟨f, hf⟩, Subtype.ext (by
      change (f x : ℕ) = (y : ℕ)
      rw [symSubgroupEquiv_symm_apply_coe]
      exact hxy)⟩

/-- Every Sylow `p`-subgroup of `Perm Ω` on a finite set `Ω` of cardinality `p ^ k` acts
transitively on `Ω`. -/
theorem isPretransitive_sylow_perm_prime_pow {Ω : Type*} [Fintype Ω]
    {p k : ℕ} [Fact p.Prime] (hcard : Fintype.card Ω = p ^ k)
    (P : Sylow p (Equiv.Perm Ω)) : MulAction.IsPretransitive P Ω := by
  classical
  have heq_card : Fintype.card (omegaPow p k) = Fintype.card Ω := by
    rw [Fintype.card_coe, card_omegaPow, hcard]
  let e : omegaPow p k ≃ Ω := Fintype.equivOfCardEq heq_card
  let P₀ : Sylow p (Equiv.Perm Ω) :=
    (sylowPk p k).mapSurjective (f := e.permCongrHom.toMonoidHom) e.permCongrHom.surjective
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (Equiv.Perm Ω) P₀ P
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq (subgroupPk p k) (e.symm (c⁻¹ x)) (e.symm (c⁻¹ y))
  have hg₀_mem : e.permCongrHom g₀.1 ∈ P₀ := ⟨g₀.1, g₀.2, rfl⟩
  have hmemP : c * e.permCongrHom g₀.1 * c⁻¹ ∈ P := by
    rw [← hc]
    change _ ∈ ((c • P₀ : Sylow p (Equiv.Perm Ω)) : Subgroup (Equiv.Perm Ω))
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj c) _ hg₀_mem
  refine ⟨⟨c * e.permCongrHom g₀.1 * c⁻¹, hmemP⟩, ?_⟩
  change c (e.permCongr (g₀ : Equiv.Perm (omegaPow p k)) (c⁻¹ x)) = y
  rw [Equiv.permCongr_apply]
  have hg₀' : (g₀ : Equiv.Perm (omegaPow p k)) (e.symm (c⁻¹ x)) = e.symm (c⁻¹ y) := hg₀
  rw [hg₀', e.apply_symm_apply]
  exact c.apply_symm_apply y

end Papers.arxiv_2603_09369
