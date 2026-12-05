module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16516.DualHarmonic
public import Papers.arxiv_2608_16516.MaskTree

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Rademacher Coset Decomposition and the Fine Mapping

This module formalizes:
1. **Rademacher block products and coset decomposition**: `rademacherBlockProd` and
   `existsUnique_dualAnnihilatorSubgroup_add_decomp`, proving that every $\chi \in G_{n+L}^\bot$
   decomposes uniquely as $\psi \cdot \prod_{j=0}^{L-1} r_{n+j}^{a_j}$ with $\psi \in G_n^\bot$
   and $a_j \in \{0, \dots, p-1\}$.
2. **Fine mapping**: `rademacherDigit` and `fineMap`, establishing $\lambda(G_n^\bot) = [0, p^n]$.

## Main declarations

- `Papers.arxiv_2608_16516.rademacherBlockProd`,
  `Papers.arxiv_2608_16516.rademacherBlockProd_mem_dualAnnihilatorSubgroup`,
  `Papers.arxiv_2608_16516.charPair_rademacherBlockProd_basicElem`,
  `Papers.arxiv_2608_16516.existsUnique_dualAnnihilatorSubgroup_add_decomp`: unique coset
  decomposition of $G_{n+L}^\bot$ over $G_n^\bot$.
- `Papers.arxiv_2608_16516.rademacherDigit`, `Papers.arxiv_2608_16516.fineMap`,
  `Papers.arxiv_2608_16516.fineMap_image_dualAnnihilatorSubgroup`: Fine mapping
  $\lambda : X \to [0, \infty)$ with $\lambda(G_n^\bot) = [0, p^n]$.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (Section 2, lines 205--210,
and Section 3, lines 311--319).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Pointwise

namespace Papers.arxiv_2608_16516

/-! ### Block Products and Coset Decomposition of $G_{n+L}^\bot / G_n^\bot$ -/

/-- Finite Rademacher block product $\prod_{j=0}^{L-1} r_{n+j}^{a_j}$. -/
noncomputable def rademacherBlockProd (p : ℕ) [NeZero p] (n : ℤ) (L : ℕ)
    (a : Fin L → ℕ) : VilenkinDual p :=
  ∏ j : Fin L, rademacherChar p (n + (j.1 : ℤ)) ^ a j

/-- Definitional unfolding of `rademacherBlockProd`. -/
theorem rademacherBlockProd_def (p : ℕ) [NeZero p] (n : ℤ) (L : ℕ) (a : Fin L → ℕ) :
    rademacherBlockProd p n L a = ∏ j : Fin L, rademacherChar p (n + (j.1 : ℤ)) ^ a j :=
  rfl

/-- Every block product $\prod_{j=0}^{L-1} r_{n+j}^{a_j}$ belongs to $G_{n+L}^\bot$. -/
theorem rademacherBlockProd_mem_dualAnnihilatorSubgroup (p : ℕ) [NeZero p] (n : ℤ) (L : ℕ)
    (a : Fin L → ℕ) :
    rademacherBlockProd p n L a ∈ dualAnnihilatorSubgroup p (n + (L : ℤ)) := by
  refine Subgroup.prod_mem _ fun j _ ↦ Subgroup.pow_mem _ ?_ _
  have hj : (j.1 : ℤ) < L := Nat.cast_lt.mpr j.2
  refine dualAnnihilatorSubgroup_mono p (m := n + (j.1 : ℤ) + 1) (n := n + (L : ℤ)) (by omega) ?_
  exact rademacherChar_mem_dualAnnihilatorSubgroup_succ p (n + (j.1 : ℤ))

private lemma charPair_prod_left {ι : Type*} (p : ℕ) (s : Finset ι)
    (f : ι → VilenkinDual p) (x : VilenkinGroup p) :
    charPair p (∏ j ∈ s, f j) x = ∏ j ∈ s, charPair p (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, charPair_mul_left, ih]

/-- Pairing a block product $\prod_{j=0}^{L-1} r_{n+j}^{a_j}$ with $g_{n+i}$ yields
$\omega_p^{a_i}$. -/
@[simp]
theorem charPair_rademacherBlockProd_basicElem (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) (L : ℕ)
    (a : Fin L → ℕ) (i : Fin L) :
    charPair p (rademacherBlockProd p n L a) (basicElem p (n + (i.1 : ℤ))) =
      (omegaCircle p : ℂ) ^ a i := by
  rw [rademacherBlockProd_def, charPair_prod_left, Finset.prod_eq_single i]
  · rw [charPair_pow_left, charPair_rademacherChar_basicElem_self p hp (n + (i.1 : ℤ))]
  · intro j _ hji
    have hne : n + (i.1 : ℤ) ≠ n + (j.1 : ℤ) := fun h ↦ hji (Fin.ext (by omega))
    rw [charPair_pow_left, charPair_rademacherChar_basicElem_of_ne p hne, one_pow]
  · intro hi_not
    exact absurd (Finset.mem_univ i) hi_not

/-- Unique coset decomposition of $G_{n+L}^\bot$ over $G_n^\bot$: every $\chi \in G_{n+L}^\bot$
writes uniquely as $\psi \cdot \prod_{j=0}^{L-1} r_{n+j}^{a_j}$ with $\psi \in G_n^\bot$ and
$a_j < p$. -/
theorem existsUnique_dualAnnihilatorSubgroup_add_decomp {p : ℕ} [NeZero p] (hp : 1 < p) (n : ℤ) :
    ∀ (L : ℕ) {χ : VilenkinDual p}, χ ∈ dualAnnihilatorSubgroup p (n + (L : ℤ)) →
      ∃! pair : VilenkinDual p × (Fin L → ℕ),
        pair.1 ∈ dualAnnihilatorSubgroup p n ∧ (∀ j : Fin L, pair.2 j < p) ∧
          χ = pair.1 * rademacherBlockProd p n L pair.2
  | 0, χ, hχ => by
    simp only [Nat.cast_zero, add_zero] at hχ
    refine ⟨(χ, Fin.elim0), ⟨hχ, fun j ↦ Fin.elim0 j, by simp [rademacherBlockProd]⟩, ?_⟩
    rintro ⟨ψ, a⟩ ⟨hψ, _, hEq⟩
    ext
    · simp [rademacherBlockProd] at hEq
      exact hEq.symm
    · rename_i j
      exact Fin.elim0 j
  | L + 1, χ, hχ => by
    have hχ' : χ ∈ dualAnnihilatorSubgroup p ((n + (L : ℤ)) + 1) := by
      convert hχ using 2
      push_cast
      ring
    obtain ⟨⟨χ₁, aL⟩, ⟨hχ₁, haL, hEq₁⟩, huniq₁⟩ :=
      existsUnique_dualAnnihilatorSubgroup_succ_decomp hp (n + (L : ℤ)) hχ'
    obtain ⟨⟨ψ, a_init⟩, ⟨hψ, ha_init, hEq₀⟩, huniq₀⟩ :=
      existsUnique_dualAnnihilatorSubgroup_add_decomp hp n L hχ₁
    let a : Fin (L + 1) → ℕ := Fin.snoc a_init aL
    have ha : ∀ j : Fin (L + 1), a j < p := fun j ↦
      Fin.lastCases (by simpa [a] using haL) (fun i ↦ by simpa [a] using ha_init i) j
    have hprod : rademacherBlockProd p n (L + 1) a =
        rademacherBlockProd p n L a_init * rademacherChar p (n + (L : ℤ)) ^ aL := by
      simp [rademacherBlockProd, a, Fin.prod_univ_castSucc]
    refine ⟨(ψ, a), ⟨hψ, ha, by rw [hEq₁, hEq₀, hprod, mul_assoc]⟩, ?_⟩
    rintro ⟨ψ', a'⟩ ⟨hψ', ha', hEq'⟩
    have hprod' : rademacherBlockProd p n (L + 1) a' =
        rademacherBlockProd p n L (Fin.init a') *
          rademacherChar p (n + (L : ℤ)) ^ a' (Fin.last L) := by
      simp [rademacherBlockProd, Fin.prod_univ_castSucc, Fin.init]
    have hmem_init : ψ' * rademacherBlockProd p n L (Fin.init a') ∈
        dualAnnihilatorSubgroup p (n + (L : ℤ)) :=
      Subgroup.mul_mem _ (dualAnnihilatorSubgroup_mono p (by omega) hψ')
        (rademacherBlockProd_mem_dualAnnihilatorSubgroup p n L (Fin.init a'))
    have hpair1 := huniq₁ (ψ' * rademacherBlockProd p n L (Fin.init a'), a' (Fin.last L))
      ⟨hmem_init, ha' (Fin.last L), by rw [hEq', hprod', mul_assoc]⟩
    have hχ₁_eq : ψ' * rademacherBlockProd p n L (Fin.init a') = χ₁ :=
      congr_arg Prod.fst hpair1
    have haL_eq : a' (Fin.last L) = aL := congr_arg Prod.snd hpair1
    have hpair0 := huniq₀ (ψ', Fin.init a') ⟨hψ', fun j ↦ ha' j.castSucc, hχ₁_eq.symm⟩
    have hψ_eq : ψ' = ψ := congr_arg Prod.fst hpair0
    have hainit_eq : Fin.init a' = a_init := congr_arg Prod.snd hpair0
    ext
    · exact hψ_eq
    · rename_i j
      dsimp only
      refine Fin.lastCases ?_ ?_ j
      · simpa [a] using haL_eq
      · intro i
        simpa [a, Fin.init] using congr_fun hainit_eq i

/-! ### Fine Mapping $\lambda : X \to [0, \infty)$ -/

lemma exists_rademacherDigit_aux {p : ℕ} [NeZero p] (χ : VilenkinDual p) (j : ℤ) :
    ∃ i : Fin p, χ (Multiplicative.ofAdd (basicElem p j)) = omegaCircle p ^ i.1 := by
  have hpow : (χ (Multiplicative.ofAdd (basicElem p j))) ^ p = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_basicElem_eq_zero, ofAdd_zero, map_one]
  by_cases hp1 : p = 1
  · subst hp1
    exact ⟨⟨0, zero_lt_one⟩, by simpa using hpow⟩
  · have hp : 1 < p := by
      have := NeZero.ne p
      omega
    exact exists_fin_pow_of_pow_p_eq_one hp hpow

/-- The unique $j$-th base-$p$ Rademacher exponent $\alpha_j(\chi) \in \{0, \dots, p-1\}$ such
that $(\chi, g_j) = \omega_p^{\alpha_j(\chi)}$. -/
noncomputable def rademacherDigit (p : ℕ) [NeZero p] (χ : VilenkinDual p) (j : ℤ) : ℕ :=
  (Classical.choose (exists_rademacherDigit_aux χ j)).1

private lemma rademacherDigit_spec {p : ℕ} [NeZero p] (χ : VilenkinDual p) (j : ℤ) :
    rademacherDigit p χ j < p ∧
      charPair p χ (basicElem p j) = (omegaCircle p : ℂ) ^ rademacherDigit p χ j := by
  refine ⟨(Classical.choose (exists_rademacherDigit_aux χ j)).2, ?_⟩
  rw [charPair_def]
  exact congr_arg (fun z : Circle ↦ (z : ℂ))
    (Classical.choose_spec (exists_rademacherDigit_aux χ j))

private lemma rademacherDigit_eq_zero_of_mem_dualAnnihilatorSubgroup {p : ℕ} [NeZero p] (hp : 1 < p)
    {n j : ℤ} {χ : VilenkinDual p} (hχ : χ ∈ dualAnnihilatorSubgroup p n) (hjn : n ≤ j) :
    rademacherDigit p χ j = 0 := by
  obtain ⟨hd_lt, hd_eq⟩ := rademacherDigit_spec χ j
  have h1 : charPair p χ (basicElem p j) = 1 :=
    hχ (basicElem p j) (filtrationSubgroup_anti p hjn (basicElem_mem_filtrationSubgroup p j))
  rw [h1] at hd_eq
  have hfin : (⟨0, Nat.zero_lt_of_lt hd_lt⟩ : Fin p) = ⟨rademacherDigit p χ j, hd_lt⟩ :=
    omegaCircle_pow_injective_fin hp (by simpa using hd_eq)
  exact (congr_arg Fin.val hfin).symm

/-- The Fine mapping $\lambda : X \to \mathbb{R}$, sending
$\chi = \prod_{j=-\infty}^m r_j^{\alpha_j}$ to $\sum_{j \in \mathbb{Z}} \alpha_j p^j$. -/
noncomputable def fineMap (p : ℕ) [NeZero p] (χ : VilenkinDual p) : ℝ :=
  ∑' j : ℤ, (rademacherDigit p χ j : ℝ) * (p : ℝ) ^ j

/-- Definitional unfolding of `fineMap`. -/
theorem fineMap_def (p : ℕ) [NeZero p] (χ : VilenkinDual p) :
    fineMap p χ = ∑' j : ℤ, (rademacherDigit p χ j : ℝ) * (p : ℝ) ^ j :=
  rfl

private lemma fineMap_eq_tsum_nat {p : ℕ} [NeZero p] (hp : 1 < p) {χ : VilenkinDual p} {n : ℤ}
    (hχ : χ ∈ dualAnnihilatorSubgroup p n) :
    fineMap p χ = ∑' k : ℕ, (rademacherDigit p χ (n - 1 - (k : ℤ)) : ℝ) *
      (p : ℝ) ^ (n - 1 - (k : ℤ)) := by
  rw [fineMap_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ n - 1 - (k.1 : ℤ))
    (fun a b h ↦ Subtype.ext (by dsimp at h; omega)) ?_ ?_
  · rintro j hj
    simp only [Function.mem_support, ne_eq] at hj
    have hjn : j < n := by
      by_contra hge
      push Not at hge
      rw [rademacherDigit_eq_zero_of_mem_dualAnnihilatorSubgroup hp hχ hge, Nat.cast_zero,
        zero_mul] at hj
      exact hj rfl
    have hmem : (n - 1 - j).toNat ∈ Function.support
        (fun k : ℕ ↦ (rademacherDigit p χ (n - 1 - (k : ℤ)) : ℝ) *
          (p : ℝ) ^ (n - 1 - (k : ℤ))) := by
      simp only [Function.mem_support, ne_eq] at hj ⊢
      have heq : n - 1 - ((n - 1 - j).toNat : ℤ) = j := by omega
      rwa [heq]
    exact ⟨⟨(n - 1 - j).toNat, hmem⟩, by dsimp only; omega⟩
  · intro k
    rfl

private lemma monnaMap_zero_eq_tsum_nat (p : ℕ) {x : VilenkinGroup p}
    (hx : x ∈ filtrationSubgroup p 0) :
    monnaMap p x = ∑' k : ℕ, ((x (k : ℤ)).val : ℝ) * (p : ℝ) ^ (-(k : ℤ) - 1) := by
  rw [monnaMap_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ (k.1 : ℤ))
    (fun _ _ h ↦ Subtype.ext (Int.ofNat.inj h)) ?_ ?_
  · rintro j hj
    simp only [Function.mem_support, ne_eq] at hj
    have hj0 : 0 ≤ j := by
      by_contra hlt
      push Not at hlt
      rw [hx j hlt, ZMod.val_zero, Nat.cast_zero, zero_mul] at hj
      exact hj rfl
    have hmem : j.toNat ∈ Function.support
        (fun k : ℕ ↦ ((x (k : ℤ)).val : ℝ) * (p : ℝ) ^ (-(k : ℤ) - 1)) := by
      simp only [Function.mem_support, ne_eq] at hj ⊢
      have heq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      rwa [heq]
    exact ⟨⟨j.toNat, hmem⟩, Int.toNat_of_nonneg hj0⟩
  · intro k
    rfl

/-- For `1 < p`, the Fine mapping $\lambda$ maps $G_n^\bot$ onto $[0, p^n]$. -/
theorem fineMap_image_dualAnnihilatorSubgroup {p : ℕ} [NeZero p] (hp : 1 < p) (n : ℤ) :
    fineMap p '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) =
      Set.Icc (0 : ℝ) ((p : ℝ) ^ n) := by
  have : Fact (1 < p) := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp)
  have hgeom_summable :
      Summable (fun k : ℕ ↦ (((p : ℝ) - 1) * (p : ℝ) ^ (n - 1)) * ((p : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left _
  have hgeom_sum :
      ∑' k : ℕ, (((p : ℝ) - 1) * (p : ℝ) ^ (n - 1)) * ((p : ℝ)⁻¹) ^ k = (p : ℝ) ^ n := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]
    have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hp).ne'
    have hz : (p : ℝ) ^ (n - 1) = (p : ℝ) ^ n * (p : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne', zpow_neg_one]
    rw [hz]
    field_simp [hp_pos.ne', hp1]
  have hterm_le : ∀ (χ : VilenkinDual p) (k : ℕ),
      (rademacherDigit p χ (n - 1 - (k : ℤ)) : ℝ) * (p : ℝ) ^ (n - 1 - (k : ℤ)) ≤
        (((p : ℝ) - 1) * (p : ℝ) ^ (n - 1)) * ((p : ℝ)⁻¹) ^ k := by
    intro χ k
    have hd_le : (rademacherDigit p χ (n - 1 - (k : ℤ)) : ℝ) ≤ (p : ℝ) - 1 := by
      have hlt : rademacherDigit p χ (n - 1 - (k : ℤ)) + 1 ≤ p :=
        (rademacherDigit_spec χ _).1
      have : (rademacherDigit p χ (n - 1 - (k : ℤ)) : ℝ) + 1 ≤ p := by exact_mod_cast hlt
      linarith
    have hzpow : (p : ℝ) ^ (n - 1 - (k : ℤ)) = (p : ℝ) ^ (n - 1) * ((p : ℝ)⁻¹) ^ k := by
      rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne', zpow_neg, zpow_natCast, inv_pow]
    rw [hzpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd_le (zpow_nonneg hp_pos.le _)) (pow_nonneg hinv_nonneg _)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨χ, hχ, rfl⟩
    refine ⟨tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hp_pos.le _), ?_⟩
    rw [fineMap_eq_tsum_nat hp hχ]
    have hnat : Summable (fun k : ℕ ↦ (rademacherDigit p χ (n - 1 - (k : ℤ)) : ℝ) *
        (p : ℝ) ^ (n - 1 - (k : ℤ))) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hp_pos.le _))
        (hterm_le χ) hgeom_summable
    exact (hnat.tsum_le_tsum (hterm_le χ) hgeom_summable).trans_eq hgeom_sum
  · intro y ⟨hy0, hyn⟩
    have hy0' : 0 ≤ y * (p : ℝ) ^ (-n) := mul_nonneg hy0 (zpow_nonneg hp_pos.le _)
    have hyn' : y * (p : ℝ) ^ (-n) ≤ (p : ℝ) ^ (-(0 : ℤ)) := by
      simp only [neg_zero, zpow_zero]
      calc
        y * (p : ℝ) ^ (-n) ≤ (p : ℝ) ^ n * (p : ℝ) ^ (-n) :=
          mul_le_mul_of_nonneg_right hyn (zpow_nonneg hp_pos.le _)
        _ = 1 := by rw [← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero]
    have hmem0 : y * (p : ℝ) ^ (-n) ∈ Set.Icc (0 : ℝ) ((p : ℝ) ^ (-(0 : ℤ))) := ⟨hy0', hyn'⟩
    rw [← monnaMap_image_filtrationSubgroup p hp 0] at hmem0
    obtain ⟨x, hx0, hx_monna⟩ := hmem0
    let term : ℕ → VilenkinGroup p → Circle := fun k g ↦
      omegaCircle p ^ ((x (k : ℤ)).val * (g (n - 1 - (k : ℤ))).val)
    have hsupp : ∀ g : VilenkinGroup p, (Function.mulSupport (fun k : ℕ ↦ term k g)).Finite := by
      intro g
      obtain ⟨m, hm⟩ := exists_lower_bound g
      refine (Set.finite_Iio (n - m).toNat).subset fun k hk ↦ ?_
      simp only [Function.mem_mulSupport, ne_eq, Set.mem_Iio] at hk ⊢
      by_contra hge
      push Not at hge
      have hlt : n - 1 - (k : ℤ) < m := by omega
      simp [term, hm _ hlt] at hk
    have hterm_mul : ∀ (k : ℕ) (g₁ g₂ : VilenkinGroup p),
        term k (g₁ + g₂) = term k g₁ * term k g₂ := by
      intro k g₁ g₂
      dsimp only [term]
      rw [RestrictedProduct.add_apply]
      have hmod : (x (k : ℤ)).val * (g₁ (n - 1 - (k : ℤ)) + g₂ (n - 1 - (k : ℤ))).val ≡
          (x (k : ℤ)).val * (g₁ (n - 1 - (k : ℤ))).val +
            (x (k : ℤ)).val * (g₂ (n - 1 - (k : ℤ))).val [MOD p] := by
        rw [ZMod.val_add, ← mul_add]
        exact Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
      rw [← pow_add, ← Nat.div_add_mod ((x (k : ℤ)).val * (g₁ _ + g₂ _).val) p, pow_add,
        pow_mul, omegaCircle_pow_self, one_pow, one_mul,
        ← Nat.div_add_mod ((x (k : ℤ)).val * (g₁ _).val + (x (k : ℤ)).val * (g₂ _).val) p,
        pow_add, pow_mul, omegaCircle_pow_self, one_pow, one_mul]
      exact congr_arg (omegaCircle p ^ ·) hmod
    let rawFn : VilenkinGroup p → Circle := fun g ↦ ∏ᶠ k : ℕ, term k g
    have hraw_zero : rawFn 0 = 1 := by
      simp [rawFn, term]
    have hraw_add : ∀ g₁ g₂ : VilenkinGroup p, rawFn (g₁ + g₂) = rawFn g₁ * rawFn g₂ := by
      intro g₁ g₂
      dsimp only [rawFn]
      simp_rw [hterm_mul]
      exact finprod_mul_distrib (hsupp g₁) (hsupp g₂)
    have hraw_Gn : ∀ g ∈ filtrationSubgroup p n, rawFn g = 1 := by
      intro g hg
      dsimp only [rawFn]
      refine finprod_eq_one_of_forall_eq_one fun k ↦ ?_
      simp [term, hg (n - 1 - (k : ℤ)) (by omega)]
    have hraw_lc : IsLocallyConstant rawFn := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g₀
      have hnhds : (fun g ↦ g - g₀) ⁻¹' (filtrationSubgroup p n : Set (VilenkinGroup p)) ∈
          𝓝 g₀ :=
        (continuous_sub_right g₀).continuousAt.preimage_mem_nhds
          ((isOpen_filtrationSubgroup p n).mem_nhds (by simp))
      filter_upwards [hnhds] with g hg
      have hdecomp : g = g₀ + (g - g₀) := by abel
      rw [hdecomp, hraw_add, hraw_Gn (g - g₀) hg, mul_one]
    let χ : VilenkinDual p :=
      { toFun := fun g ↦ rawFn g.toAdd
        map_one' := hraw_zero
        map_mul' := fun g₁ g₂ ↦ hraw_add g₁.toAdd g₂.toAdd
        continuous_toFun := hraw_lc.continuous }
    have hχ_mem : χ ∈ dualAnnihilatorSubgroup p n := fun g hg ↦ by
      rw [charPair_def]
      exact Circle.coe_eq_one.mpr (hraw_Gn g hg)
    have hχ_dig : ∀ k : ℕ, rademacherDigit p χ (n - 1 - (k : ℤ)) = (x (k : ℤ)).val := by
      intro k
      obtain ⟨hd_lt, hd_eq⟩ := rademacherDigit_spec χ (n - 1 - (k : ℤ))
      have hval : rawFn (basicElem p (n - 1 - (k : ℤ))) = omegaCircle p ^ (x (k : ℤ)).val := by
        dsimp only [rawFn, term]
        rw [finprod_eq_single _ k]
        · rw [basicElem_apply_self, ZMod.val_one, mul_one]
        · intro j hjk
          have hne : n - 1 - (k : ℤ) ≠ n - 1 - (j : ℤ) := by omega
          rw [basicElem_apply_of_ne p hne.symm, ZMod.val_zero, mul_zero, pow_zero]
      have hpair : charPair p χ (basicElem p (n - 1 - (k : ℤ))) =
          (omegaCircle p : ℂ) ^ (x (k : ℤ)).val := by
        change ((rawFn (basicElem p (n - 1 - (k : ℤ))) : Circle) : ℂ) = _
        rw [hval]
        rfl
      rw [hpair] at hd_eq
      have hfin : (⟨(x (k : ℤ)).val, ZMod.val_lt _⟩ : Fin p) =
          ⟨rademacherDigit p χ (n - 1 - (k : ℤ)), hd_lt⟩ :=
        omegaCircle_pow_injective_fin hp hd_eq
      exact (congr_arg Fin.val hfin).symm
    refine ⟨χ, hχ_mem, ?_⟩
    rw [fineMap_eq_tsum_nat hp hχ_mem]
    have hsum_eq :
        (∑' k : ℕ, (rademacherDigit p χ (n - 1 - (k : ℤ)) : ℝ) * (p : ℝ) ^ (n - 1 - (k : ℤ))) =
          (p : ℝ) ^ n * ∑' k : ℕ, ((x (k : ℤ)).val : ℝ) * (p : ℝ) ^ (-(k : ℤ) - 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [hχ_dig k]
      have hzpow : (p : ℝ) ^ (n - 1 - (k : ℤ)) = (p : ℝ) ^ n * (p : ℝ) ^ (-(k : ℤ) - 1) := by
        rw [← zpow_add₀ hp_pos.ne']
        congr 1
        ring
      rw [hzpow]
      ring
    rw [hsum_eq, ← monnaMap_zero_eq_tsum_nat p hx0, hx_monna, ← mul_assoc, mul_comm ((p : ℝ) ^ n),
      mul_assoc, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero, mul_one]

end Papers.arxiv_2608_16516
