module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov,
   "Asymptotically sharp bounds for affine subspace statistics in $\mathbb F_2^n$",
   arXiv:2607.25920, https://arxiv.org/abs/2607.25920. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25920.Defs
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import Mathlib.Basic.Real.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Affine Subspace Statistics in $\mathbb{F}_2^n$: Parallel-Flat Lower Bound

This module formalizes the elementary product inequalities, the finite-$n$ parallel-flat
construction and rank probability formula, the $n \to \infty$ Gaussian binomial limit, and
Proposition 1.1 (`prop:lower`) of `arXiv:2607.25920`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_25920.prod_one_sub_ge_one_sub_sum`,
  `Papers.arxiv_2607_25920.prod_one_sub_le_one_sub_sum_add_sq`,
  `Papers.arxiv_2607_25920.sum_two_zpow_Icc`: elementary bounds for $\prod (1 - x_i)$ and the
  dyadic geometric sum $\sum_{i=k+1}^d 2^{-i}$.
- `Papers.arxiv_2607_25920.piProj`, `Papers.arxiv_2607_25920.range_piProj`,
  `Papers.arxiv_2607_25920.finrank_ker_piProj`,
  `Papers.arxiv_2607_25920.range_piProj_comp_subtype_eq_top_iff`,
  `Papers.arxiv_2607_25920.ncard_surjective_restrict_grSet`,
  `Papers.arxiv_2607_25920.eq_finite_rank_prob_le_lambdaStar`: coordinate projection onto
  $\mathbb{F}_2^{d-k}$, Grassmannian surjectivity probability, and parallel-flat construction.
- `Papers.arxiv_2607_25920.tendsto_finite_rank_prob`,
  `Papers.arxiv_2607_25920.prod_one_sub_le_lambdaStarLimit`,
  `Papers.arxiv_2607_25920.prop_lower`,
  `Papers.arxiv_2607_25920.prop_lower_asymptotic`: asymptotic limit and Proposition 1.1.

## Source correspondence

- `paper-v2.tex` (`arXiv:2607.25920`):
  - Section 1 (`L108-L117`): Proposition 1.1 (`prop:lower`, `eq:lambda`).
  - Section 2.1 (`L187-L233`): finite-rank probability (`eq:finite-rank-probability`), parallel-flat
    construction, and elementary product estimate.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25920

/-! ### Elementary Product and Geometric Sum Bounds -/

section ElementaryBounds

/-- For $0 \le x_i \le 1$, $\prod_{i \in s} (1 - x_i) \ge 1 - \sum_{i \in s} x_i$. -/
theorem prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hax := hx a (Finset.mem_insert_self a s)
    have hsx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have ihs := ih hsx
    have hS_nonneg : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi ↦ (hsx i hi).1
    have h1xa_nonneg : 0 ≤ 1 - x a := sub_nonneg.mpr hax.2
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul_nonneg : 0 ≤ x a * ∑ i ∈ s, x i := mul_nonneg hax.1 hS_nonneg
    have hstep : 1 - (x a + ∑ i ∈ s, x i) ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by
      linarith [show (1 - x a) * (1 - ∑ i ∈ s, x i) =
        1 - (x a + ∑ i ∈ s, x i) + x a * ∑ i ∈ s, x i by ring]
    exact hstep.trans (mul_le_mul_of_nonneg_left ihs h1xa_nonneg)

/-- For $0 \le x_i \le 1$, $\prod_{i \in s} (1 - x_i) \le 1 - \sum_{i \in s} x_i +
(\sum_{i \in s} x_i)^2$. -/
theorem prod_one_sub_le_one_sub_sum_add_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    ∏ i ∈ s, (1 - x i) ≤ 1 - ∑ i ∈ s, x i + (∑ i ∈ s, x i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hax := hx a (Finset.mem_insert_self a s)
    have hsx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have ihs := ih hsx
    have hS_nonneg : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi ↦ (hsx i hi).1
    have h1xa_nonneg : 0 ≤ 1 - x a := sub_nonneg.mpr hax.2
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul := mul_le_mul_of_nonneg_left ihs h1xa_nonneg
    have h1 : 0 ≤ x a * ∑ i ∈ s, x i := mul_nonneg hax.1 hS_nonneg
    have h2 : 0 ≤ x a * (∑ i ∈ s, x i) ^ 2 := mul_nonneg hax.1 (sq_nonneg _)
    have h3 : 0 ≤ x a ^ 2 := sq_nonneg _
    have hpoly : (1 - x a) * (1 - ∑ i ∈ s, x i + (∑ i ∈ s, x i) ^ 2) ≤
        1 - (x a + ∑ i ∈ s, x i) + (x a + ∑ i ∈ s, x i) ^ 2 := by
      linarith [show (1 - x a) * (1 - ∑ i ∈ s, x i + (∑ i ∈ s, x i) ^ 2) +
          (x a * ∑ i ∈ s, x i + x a * (∑ i ∈ s, x i) ^ 2 + x a ^ 2) =
          1 - (x a + ∑ i ∈ s, x i) + (x a + ∑ i ∈ s, x i) ^ 2 by ring]
    exact hmul.trans hpoly

/-- Exact dyadic geometric sum $\sum_{i = k + 1}^d 2^{-i} = (1 - 2^{-(d-k)}) 2^{-k}$ for
$k \le d$. -/
theorem sum_two_zpow_Icc {k d : ℕ} (hkd : k ≤ d) :
    ∑ i ∈ Finset.Icc (k + 1) d, (2 : ℝ) ^ (-(i : ℤ)) =
      (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) := by
  induction d, hkd using Nat.le_induction with
  | base => simp
  | succ d hkd ih =>
    have hle : k + 1 ≤ d + 1 := Nat.succ_le_succ hkd
    rw [Finset.sum_Icc_succ_top hle, ih]
    have hsub : d + 1 - k = (d - k) + 1 := by omega
    have hstep1 : (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(((d - k) + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      zify [hkd]
      ring
    have hstep2 : (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) =
        2 * (2 : ℝ) ^ (-(((d - k) + 1 : ℕ) : ℤ)) := by
      have h1 : 2 * (2 : ℝ) ^ (-(((d - k) + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(((d - k) + 1 : ℕ) : ℤ)) := by
        rw [zpow_one]
      rw [h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    rw [hsub, hstep1, hstep2]
    ring

end ElementaryBounds

/-! ### Finite-Rank Probability and Parallel-Flat Construction -/

section FiniteRankConstruction

/-- Coordinate projection $\pi : \mathbb{F}_2^n \to \mathbb{F}_2^m$ onto the first $m$
coordinates when $m \le n$. -/
def piProj (n m : ℕ) (hmn : m ≤ n) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun x i := x ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `piProj`. -/
lemma piProj_def (n m : ℕ) (hmn : m ≤ n) :
    piProj n m hmn =
      { toFun := fun x i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := by
  unfold piProj
  rfl

/-- Applying `piProj` restricts a vector to its first $m$ coordinates. -/
@[simp, grind =]
lemma piProj_apply (n m : ℕ) (hmn : m ≤ n) (x : Fin n → ZMod 2) (i : Fin m) :
    piProj n m hmn x i = x ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ := by
  unfold piProj
  rfl

/-- The coordinate projection `piProj n m hmn` is surjective. -/
lemma piProj_surjective (n m : ℕ) (hmn : m ≤ n) : Function.Surjective (piProj n m hmn) := by
  classical
  intro y
  refine ⟨fun j ↦ if hj : j.1 < m then y ⟨j.1, hj⟩ else 0, ?_⟩
  ext i
  rw [piProj_apply]
  simp [i.2]

/-- The coordinate projection `piProj n m hmn` has full range `⊤`. -/
theorem range_piProj (n m : ℕ) (hmn : m ≤ n) : LinearMap.range (piProj n m hmn) = ⊤ :=
  LinearMap.range_eq_top.mpr (piProj_surjective n m hmn)

/-- The kernel of `piProj n m hmn` has dimension $n - m$ over $\mathbb{F}_2$. -/
theorem finrank_ker_piProj (n m : ℕ) (hmn : m ≤ n) :
    Module.finrank (ZMod 2) (LinearMap.ker (piProj n m hmn)) = n - m := by
  have h := LinearMap.finrank_range_add_finrank_ker (piProj n m hmn)
  rw [range_piProj n m hmn, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h
  omega

/-- For $U \in \mathrm{Gr}(n, d)$ and $k \le d \le n$, the restriction of `piProj n (d - k)` to
$U$ is surjective iff $\dim(U \cap \ker \pi) = k$. -/
theorem range_piProj_comp_subtype_eq_top_iff {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} (hU : U ∈ grSet n d) :
    LinearMap.range ((piProj n (d - k) ((Nat.sub_le d k).trans hdn)).comp U.subtype) = ⊤ ↔
      Module.finrank (ZMod 2)
        ↥(U ⊓ LinearMap.ker (piProj n (d - k) ((Nat.sub_le d k).trans hdn))) = k := by
  set π := piProj n (d - k) ((Nat.sub_le d k).trans hdn)
  set f := π.comp U.subtype
  have hker_map : (LinearMap.ker f).map U.subtype = U ⊓ LinearMap.ker π := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.coe_comp,
      Submodule.coe_subtype, Function.comp_apply, Submodule.mem_inf, f]
    constructor
    · rintro ⟨⟨v, hv⟩, hπv, rfl⟩
      exact ⟨hv, hπv⟩
    · rintro ⟨hxU, hxker⟩
      exact ⟨⟨x, hxU⟩, hxker, rfl⟩
  have hfin_ker :
      Module.finrank (ZMod 2) (LinearMap.ker f) =
        Module.finrank (ZMod 2) ↥(U ⊓ LinearMap.ker π) := by
    rw [← hker_map]
    exact (Submodule.equivMapOfInjective U.subtype U.injective_subtype (LinearMap.ker f)).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hfin_ker, mem_grSet_iff.mp hU] at hrk
  constructor
  · intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hrk
    omega
  · intro hdim
    rw [hdim] at hrk
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    omega

private lemma finite_submodule_zmod2 (n : ℕ) :
    Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective _ SetLike.coe_injective

private lemma finite_affineSubspace_zmod2 (n : ℕ) :
    Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective _ AffineSubspace.coe_injective

/-- Exact integer count of $d$-subspaces meeting $\ker(\pi)$ in dimension $k$. -/
theorem ncard_grSet_inf_ker_eq {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) :
    {U ∈ grSet n d |
      Module.finrank (ZMod 2)
        ↥(U ⊓ LinearMap.ker (piProj n (d - k) ((Nat.sub_le d k).trans hdn))) = k}.ncard =
      2 ^ ((d - k) * (n - d)) * qBinom 2 (n - d + k) k := by
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) := finite_submodule_zmod2 n
  set π := piProj n (d - k) ((Nat.sub_le d k).trans hdn)
  have hcnt := Submodule.natCard_finrank_eq_and_finrank_inf_eq
    (F := ZMod 2) (V := Fin n → ZMod 2) (LinearMap.ker π) hkd
  rw [Nat.card_zmod, Module.finrank_fin_fun, finrank_ker_piProj] at hcnt
  have hsub1 : n - (d - k) = n - d + k := by omega
  have hsub2 : n - (n - d + k) = d - k := by omega
  have hsub3 : n - d + k - k = n - d := by omega
  rw [hsub1, hsub2, hsub3, qBinom_self, mul_one, mul_comm (n - d) (d - k),
    mul_comm (qBinom 2 (n - d + k) k)] at hcnt
  have hset : {U ∈ grSet n d | Module.finrank (ZMod 2) ↥(U ⊓ LinearMap.ker π) = k} =
      {U : Submodule (ZMod 2) (Fin n → ZMod 2) |
        Module.finrank (ZMod 2) U = d ∧
          Module.finrank (ZMod 2) ↥(U ⊓ LinearMap.ker π) = k} := by
    ext U
    simp [grSet_def]
  rw [hset, ← Nat.card_coe_set_eq]
  exact hcnt

/-- Finite-rank Grassmannian probability formula: the fraction of $U \in \mathrm{Gr}(n, d)$ on
which $\pi|_U$ is surjective equals
$2^{(d-k)(n-d)} \binom{n - d + k}{k}_2 / \binom{n}{d}_2$. -/
theorem ncard_surjective_restrict_grSet {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) :
    ({U ∈ grSet n d |
        Module.finrank (ZMod 2)
          ↥(U ⊓ LinearMap.ker (piProj n (d - k) ((Nat.sub_le d k).trans hdn))) = k}.ncard : ℝ) /
      ((grSet n d).ncard : ℝ) =
      ((2 : ℝ) ^ ((d - k) * (n - d)) * ((qBinom 2 (n - d + k) k : ℕ) : ℝ)) /
        ((qBinom 2 n d : ℕ) : ℝ) := by
  rw [ncard_grSet_inf_ker_eq hkd hdn, ncard_grSet n d]
  push_cast
  rfl

/-- Whenever $k \le d$ and $j \cdot 2^k \le 2^d$, there exists a subset
$T \subseteq \mathbb{F}_2^{d-k}$ of cardinality $j$. -/
lemma exists_finset_card_eq_of_le {d k j : ℕ} (hkd : k ≤ d) (hjd : j * 2 ^ k ≤ 2 ^ d) :
    ∃ T : Finset (Fin (d - k) → ZMod 2), T.card = j := by
  have hpow : 2 ^ d = 2 ^ (d - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkd]
  have hj_le : j ≤ 2 ^ (d - k) := by
    rw [hpow] at hjd
    exact Nat.le_of_mul_le_mul_right hjd (pow_pos (by norm_num) k)
  have hcard : (Finset.univ : Finset (Fin (d - k) → ZMod 2)).card = 2 ^ (d - k) := by
    simp [ZMod.card]
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (hcard ▸ hj_le)
  exact ⟨T, hT⟩

/-- Every affine flat $F \in \mathrm{Aff}(n, d)$ whose direction restricts surjectively under
$\pi : \mathbb{F}_2^n \to \mathbb{F}_2^{d-k}$ with kernel intersection dimension $k$ meets
$\pi^{-1}(T)$ in exactly $|T| \cdot 2^k$ points. -/
theorem ncard_inter_piProj_preimage {n m k : ℕ} (hmn : m ≤ n) (T : Finset (Fin m → ZMod 2))
    {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hFne : (F : Set (Fin n → ZMod 2)).Nonempty)
    (hsurj : LinearMap.range ((piProj n m hmn).comp F.direction.subtype) = ⊤)
    (hker : Module.finrank (ZMod 2) ↥(F.direction ⊓ LinearMap.ker (piProj n m hmn)) = k) :
    ((F : Set (Fin n → ZMod 2)) ∩
      (piProj n m hmn ⁻¹' (T : Set (Fin m → ZMod 2)))).ncard = T.card * 2 ^ k := by
  classical
  set π := piProj n m hmn
  let S := Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ F ∧ π x ∈ T)
  have hncard_S :
      ((F : Set (Fin n → ZMod 2)) ∩ (π ⁻¹' (T : Set (Fin m → ZMod 2)))).ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [S]
  rw [hncard_S]
  have hpart :
      S = T.biUnion (fun t ↦ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ F ∧ π x = t)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
    exact ⟨fun ⟨hxF, hxT⟩ ↦ ⟨π x, hxT, hxF, rfl⟩, fun ⟨t, htT, hxF, hxt⟩ ↦ ⟨hxF, hxt ▸ htT⟩⟩
  have hdisj :
      (T : Set (Fin m → ZMod 2)).PairwiseDisjoint
        (fun t ↦ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ F ∧ π x = t)) := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hfiber : ∀ t ∈ T,
      (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ F ∧ π x = t)).card = 2 ^ k := by
    intro t _
    obtain ⟨x₀, hx₀⟩ := hFne
    have ht_mem : t - π x₀ ∈ LinearMap.range (π.comp F.direction.subtype) := by
      rw [hsurj]
      trivial
    obtain ⟨⟨u₀, hu₀⟩, hu₀_eq⟩ := ht_mem
    let y₀ : Fin n → ZMod 2 := u₀ + x₀
    have hy₀ : y₀ ∈ F := F.vadd_mem_of_mem_direction hu₀ hx₀
    have hπy₀ : π y₀ = t := by
      have h1 : π u₀ = t - π x₀ := hu₀_eq
      change π (u₀ + x₀) = t
      rw [map_add, h1, sub_add_cancel]
    have hbij :
        (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ F ∧ π x = t)).card =
          Fintype.card ↥(F.direction ⊓ LinearMap.ker π) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij'
        (fun x hx ↦
          have hx' : x ∈ F ∧ π x = t := (Finset.mem_filter.mp hx).2
          ⟨x - y₀, Submodule.mem_inf.mpr ⟨AffineSubspace.vsub_mem_direction hx'.1 hy₀, by
            rw [LinearMap.mem_ker, map_sub, hx'.2, hπy₀, sub_self]⟩⟩)
        (fun v _ ↦ v.1 + y₀) ?_ ?_ ?_ ?_
      · intro x _
        exact Finset.mem_univ _
      · intro v _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hv : (v : Fin n → ZMod 2) ∈ F.direction ⊓ LinearMap.ker π := v.2
        refine ⟨F.vadd_mem_of_mem_direction hv.1 hy₀, ?_⟩
        rw [map_add, LinearMap.mem_ker.mp hv.2, zero_add, hπy₀]
      · intro x _
        simp [sub_add_cancel]
      · intro v _
        ext i
        simp [add_sub_cancel_right]
    rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(F.direction ⊓ LinearMap.ker π)),
      ZMod.card, hker]
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- For $k \le d \le n$ and $j \cdot 2^k \le 2^d$, the finite-rank Grassmannian probability
bounds $\lambda^*(n, d, j 2^k)$ from below. -/
theorem eq_finite_rank_prob_le_lambdaStar {n d k j : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (hjd : j * 2 ^ k ≤ 2 ^ d) :
    ((2 : ℝ) ^ ((d - k) * (n - d)) * ((qBinom 2 (n - d + k) k : ℕ) : ℝ)) /
        ((qBinom 2 n d : ℕ) : ℝ) ≤
      lambdaStar n d (j * 2 ^ k) := by
  classical
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) := finite_submodule_zmod2 n
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace_zmod2 n
  obtain ⟨T, hTcard⟩ := exists_finset_card_eq_of_le hkd hjd
  let hmn : d - k ≤ n := (Nat.sub_le d k).trans hdn
  let π := piProj n (d - k) hmn
  let A : Set (Fin n → ZMod 2) := π ⁻¹' (T : Set (Fin (d - k) → ZMod 2))
  let 𝒢 : Set (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    {U ∈ grSet n d | Module.finrank (ZMod 2) ↥(U ⊓ LinearMap.ker π) = k}
  let ℱ₀ : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    {F ∈ affSet n d | F.direction ∈ 𝒢}
  let ℱ₁ : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    {F ∈ affSet n d | ((F : Set (Fin n → ZMod 2)) ∩ A).ncard = j * 2 ^ k}
  have hsub : ℱ₀ ⊆ ℱ₁ := by
    intro F ⟨hF, hFdir⟩
    refine ⟨hF, ?_⟩
    have hFne : (F : Set (Fin n → ZMod 2)).Nonempty := (mem_affSet_iff.mp hF).1
    have hdir_gr : F.direction ∈ grSet n d := hFdir.1
    have hker : Module.finrank (ZMod 2) ↥(F.direction ⊓ LinearMap.ker π) = k := hFdir.2
    have hsurj : LinearMap.range (π.comp F.direction.subtype) = ⊤ :=
      (range_piProj_comp_subtype_eq_top_iff hkd hdn hdir_gr).mpr hker
    rw [← hTcard]
    exact ncard_inter_piProj_preimage hmn T hFne hsurj hker
  have hℱ₀_card : ℱ₀.ncard = 2 ^ (n - d) * 𝒢.ncard := by
    have hfinF : ℱ₀.Finite := Set.toFinite _
    have hfinG : 𝒢.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfinF, Set.ncard_eq_toFinset_card _ hfinG]
    have hpart : hfinF.toFinset = hfinG.toFinset.biUnion (fun U ↦
        hfinF.toFinset.filter (fun F ↦ F.direction = U)) := by
      ext F
      simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter,
        Set.mem_ofPred_eq, ℱ₀, 𝒢]
      exact ⟨fun ⟨hF, hFdir⟩ ↦ ⟨F.direction, hFdir, ⟨hF, hFdir⟩, rfl⟩,
        fun ⟨_, _, hF, _⟩ ↦ hF⟩
    have hdisj :
        (↑hfinG.toFinset : Set (Submodule (ZMod 2) (Fin n → ZMod 2))).PairwiseDisjoint
          (fun U ↦ hfinF.toFinset.filter (fun F ↦ F.direction = U)) := by
      intro U₁ _ U₂ _ hne
      refine Finset.disjoint_left.mpr fun F h₁ h₂ ↦ ?_
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
    have hterm : ∀ U ∈ hfinG.toFinset,
        (hfinF.toFinset.filter (fun F ↦ F.direction = U)).card = 2 ^ (n - d) := by
      intro U hU
      have hUmem : U ∈ 𝒢 := (Set.Finite.mem_toFinset hfinG).mp hU
      have hsub_set : (hfinF.toFinset.filter (fun F ↦ F.direction = U)).card =
          {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2) |
            F ∈ affSet n d ∧ F.direction = U}.ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext F
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, ℱ₀]
        exact ⟨fun ⟨⟨hF, _⟩, hdir⟩ ↦ ⟨hF, hdir⟩,
          fun ⟨hF, hdir⟩ ↦ ⟨⟨hF, hdir ▸ hUmem⟩, hdir⟩⟩
      rw [hsub_set, ncard_affSet_direction_eq hUmem.1]
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hprob_eq : (𝒢.ncard : ℝ) / ((grSet n d).ncard : ℝ) =
      (ℱ₀.ncard : ℝ) / ((affSet n d).ncard : ℝ) := by
    rw [hℱ₀_card, ncard_affSet, ncard_grSet]
    push_cast
    have hpow_ne : (2 : ℝ) ^ (n - d) ≠ 0 := by positivity
    field_simp [hpow_ne]
  have hle_A : (ℱ₀.ncard : ℝ) / ((affSet n d).ncard : ℝ) ≤ lambdaStarA n d (j * 2 ^ k) A := by
    rw [lambdaStarA_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
  calc ((2 : ℝ) ^ ((d - k) * (n - d)) * ((qBinom 2 (n - d + k) k : ℕ) : ℝ)) /
        ((qBinom 2 n d : ℕ) : ℝ)
      = (𝒢.ncard : ℝ) / ((grSet n d).ncard : ℝ) :=
          (ncard_surjective_restrict_grSet hkd hdn).symm
    _ = (ℱ₀.ncard : ℝ) / ((affSet n d).ncard : ℝ) := hprob_eq
    _ ≤ lambdaStarA n d (j * 2 ^ k) A := hle_A
    _ ≤ lambdaStar n d (j * 2 ^ k) := lambdaStarA_le_lambdaStar n d (j * 2 ^ k) A

end FiniteRankConstruction

/-! ### Asymptotic Limit and Parallel-Flat Lower Bound -/

section LimitAndLowerBound

private lemma finite_rank_prob_eq_prod {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) :
    ((2 : ℝ) ^ ((d - k) * (n - d)) * ((qBinom 2 (n - d + k) k : ℕ) : ℝ)) /
        ((qBinom 2 n d : ℕ) : ℝ) =
      (∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ)))) *
        ((∏ j ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (n - d + k - j))) /
          (∏ j ∈ Finset.range d, (1 - (2 : ℝ)⁻¹ ^ (n - j)))) := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hkn : k ≤ n - d + k := Nat.le_add_left k (n - d)
  rw [qBinom_natCast, qBinom_natCast]
  push_cast
  rw [qBinom_eq_pow_mul_prod_div_prod hq hkn, qBinom_eq_pow_mul_prod_div_prod hq hdn]
  have hsub_k : n - d + k - k = n - d := Nat.add_sub_cancel _ _
  rw [hsub_k]
  have hden_k_pos : 0 < ∏ j ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (j + 1)) :=
    Finset.prod_pos fun j _ ↦ sub_pos.mpr (pow_lt_one₀ (by positivity) (by norm_num) (by omega))
  have hnum_d_pos : 0 < ∏ j ∈ Finset.range d, (1 - (2 : ℝ)⁻¹ ^ (n - j)) := by
    refine Finset.prod_pos fun j hj ↦ sub_pos.mpr ?_
    have hjlt : j < d := Finset.mem_range.mp hj
    exact pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  have hsplit : ∏ j ∈ Finset.range d, (1 - (2 : ℝ)⁻¹ ^ (j + 1)) =
      (∏ j ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (j + 1))) *
        (∏ j ∈ Finset.Ico k d, (1 - (2 : ℝ)⁻¹ ^ (j + 1))) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.prod_Ico_consecutive _ (Nat.zero_le k) hkd]
  have hIco_eq : ∏ j ∈ Finset.Ico k d, (1 - (2 : ℝ)⁻¹ ^ (j + 1)) =
      ∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ))) := by
    refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      congr 1
      rw [← zpow_natCast, inv_zpow, ← zpow_neg]
  have hpow_mul : (2 : ℝ) ^ ((d - k) * (n - d)) * (2 : ℝ) ^ (k * (n - d)) =
      (2 : ℝ) ^ (d * (n - d)) := by
    rw [← pow_add, ← add_mul, Nat.sub_add_cancel hkd]
  have hpow_ne : (2 : ℝ) ^ (d * (n - d)) ≠ 0 := by positivity
  rw [hsplit, hIco_eq]
  set P_Icc := ∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ)))
  set D_k := ∏ j ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (j + 1))
  set N_k := ∏ j ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (n - d + k - j))
  set N_d := ∏ j ∈ Finset.range d, (1 - (2 : ℝ)⁻¹ ^ (n - j))
  have hIcc_pos : 0 < P_Icc := by
    refine Finset.prod_pos fun i hi ↦ sub_pos.mpr ?_
    have hi_ge : k + 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  have hDk_ne : D_k ≠ 0 := hden_k_pos.ne'
  have hNd_ne : N_d ≠ 0 := hnum_d_pos.ne'
  have hPIcc_ne : P_Icc ≠ 0 := hIcc_pos.ne'
  field_simp [hDk_ne, hNd_ne, hpow_ne, hPIcc_ne]
  rw [hpow_mul]
  ring

private lemma tendsto_prod_range_one {k : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range k, Filter.Tendsto (fun n ↦ f j n) Filter.atTop (nhds (1 : ℝ))) :
    Filter.Tendsto (fun n ↦ ∏ j ∈ Finset.range k, f j n) Filter.atTop (nhds (1 : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : Filter.Tendsto (fun n ↦ f k n) Filter.atTop (nhds (1 : ℝ)) :=
      hf k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hprev : Filter.Tendsto (fun n ↦ ∏ j ∈ Finset.range k, f j n) Filter.atTop (nhds 1) :=
      ih fun j hj ↦ hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    simpa [Finset.prod_range_succ] using hprev.mul hk

private lemma tendsto_inv_two_pow_sub (c : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ (n - c)) Filter.atTop (nhds (1 : ℝ)) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ n - c) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + c, fun n hn ↦ by omega⟩
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n - c)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hsub
  simpa using Filter.Tendsto.sub tendsto_const_nhds hpow

/-- Convergence of the finite-rank probability as $n \to \infty$:
$\lim_{n \to \infty} 2^{(d-k)(n-d)} \binom{n - d + k}{k}_2 / \binom{n}{d}_2 =
\prod_{i = k + 1}^d (1 - 2^{-i})$. -/
theorem tendsto_finite_rank_prob {d k : ℕ} (hkd : k ≤ d) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((2 : ℝ) ^ ((d - k) * (n - d)) * ((qBinom 2 (n - d + k) k : ℕ) : ℝ)) /
          ((qBinom 2 n d : ℕ) : ℝ))
      Filter.atTop
      (nhds (∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ))))) := by
  have hnum :
      Filter.Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (n - d + k - j)))
        Filter.atTop (nhds 1) := by
    refine tendsto_prod_range_one fun j _ ↦ ?_
    have hshift : Filter.Tendsto (fun n : ℕ ↦ n + k - d - j) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b + d + j, fun n hn ↦ by omega⟩
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + k - d - j))
        Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hshift
    have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ (n + k - d - j))
        Filter.atTop (nhds 1) := by
      simpa using Filter.Tendsto.sub tendsto_const_nhds hpow
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop d] with n hn
    have heq : n + k - d - j = n - d + k - j := by omega
    rw [heq]
  have hden :
      Filter.Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range d, (1 - (2 : ℝ)⁻¹ ^ (n - j)))
        Filter.atTop (nhds 1) :=
    tendsto_prod_range_one fun j _ ↦ tendsto_inv_two_pow_sub j
  have hfrac :
      Filter.Tendsto
        (fun n : ℕ ↦
          (∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ)))) *
            ((∏ j ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (n - d + k - j))) /
              (∏ j ∈ Finset.range d, (1 - (2 : ℝ)⁻¹ ^ (n - j)))))
        Filter.atTop
        (nhds (∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ))))) := by
    simpa using tendsto_const_nhds.mul (hnum.div hden (by norm_num))
  refine hfrac.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop d] with n hn
  exact (finite_rank_prob_eq_prod hkd hn).symm

/-- Product lower bound for the asymptotic maximum density: for $k \le d$ and
$j \cdot 2^k \le 2^d$, $\prod_{i=k+1}^d (1 - 2^{-i}) \le \lambda^*(d, j 2^k)$. -/
theorem prod_one_sub_le_lambdaStarLimit {d k j : ℕ} (hkd : k ≤ d) (hjd : j * 2 ^ k ≤ 2 ^ d) :
    ∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ))) ≤ lambdaStarLimit d (j * 2 ^ k) := by
  refine le_of_tendsto_of_tendsto (tendsto_finite_rank_prob hkd)
    (tendsto_lambdaStar_atTop d (j * 2 ^ k)) ?_
  filter_upwards [Filter.eventually_ge_atTop d] with n hn
  exact eq_finite_rank_prob_le_lambdaStar hkd hn hjd

private lemma two_zpow_neg_bounds (i : ℕ) :
    0 ≤ (2 : ℝ) ^ (-(i : ℤ)) ∧ (2 : ℝ) ^ (-(i : ℤ)) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(i : ℤ) ≤ 0)

/-- Linearized lower bound on $\lambda^*(d, j 2^k)$: for all $0 \le k \le d$ and
$j \cdot 2^k \le 2^d$, $1 - (1 - 2^{-(d-k)}) 2^{-k} \le \lambda^*(d, j 2^k)$. -/
theorem prop_lower {d k j : ℕ} (hkd : k ≤ d) (hjd : j * 2 ^ k ≤ 2 ^ d) :
    1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      lambdaStarLimit d (j * 2 ^ k) := by
  calc 1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ))
      = 1 - ∑ i ∈ Finset.Icc (k + 1) d, (2 : ℝ) ^ (-(i : ℤ)) := by
          rw [sum_two_zpow_Icc hkd]
    _ ≤ ∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ))) :=
          prod_one_sub_ge_one_sub_sum _ _ fun i _ ↦ two_zpow_neg_bounds i
    _ ≤ lambdaStarLimit d (j * 2 ^ k) := prod_one_sub_le_lambdaStarLimit hkd hjd

/-- Quantitative $O(2^{-2k})$ approximation between $\prod_{i=k+1}^d (1 - 2^{-i})$ and
$1 - (1 - 2^{-(d-k)}) 2^{-k}$. -/
theorem abs_prod_one_sub_sub_le {d k : ℕ} (hkd : k ≤ d) :
    |∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ))) -
        (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)))| ≤
      (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
  set P := ∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ)))
  have hlower := prod_one_sub_ge_one_sub_sum (Finset.Icc (k + 1) d)
    (fun i : ℕ ↦ (2 : ℝ) ^ (-(i : ℤ))) fun i _ ↦ two_zpow_neg_bounds i
  have hupper := prod_one_sub_le_one_sub_sum_add_sq (Finset.Icc (k + 1) d)
    (fun i : ℕ ↦ (2 : ℝ) ^ (-(i : ℤ))) fun i _ ↦ two_zpow_neg_bounds i
  rw [sum_two_zpow_Icc hkd] at hlower hupper
  have hnonneg : 0 ≤ P - (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ))) :=
    sub_nonneg.mpr hlower
  have hdiff_le :
      P - (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ))) ≤
        ((1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ))) ^ 2 := by
    linarith
  have hcoef : 0 ≤ 1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) ∧
      1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) ≤ 1 := by
    have hb := two_zpow_neg_bounds (d - k)
    exact ⟨by linarith, by linarith⟩
  have hsq : ((1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ))) ^ 2 ≤
      ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 := by
    have hmul : (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) ≤
        (2 : ℝ) ^ (-(k : ℤ)) := by
      have hkpos : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      calc (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ))
          ≤ 1 * (2 : ℝ) ^ (-(k : ℤ)) := mul_le_mul_of_nonneg_right hcoef.2 hkpos
        _ = (2 : ℝ) ^ (-(k : ℤ)) := one_mul _
    have hmul_nonneg : 0 ≤ (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) :=
      mul_nonneg hcoef.1 (by positivity)
    exact sq_le_sq' (by linarith) hmul
  have hpow_eq : ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 = (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [abs_of_nonneg hnonneg]
  exact hdiff_le.trans (hsq.trans_eq hpow_eq)

/-- Parallel-flat lower bound (asymptotic $O(2^{-2k})$ form): there exists $C > 0$ such that
for all $0 \le k \le d$ and $j \cdot 2^k \le 2^d$, the product approximation error is bounded by
$C 2^{-2k}$ and $\lambda^*(d, j 2^k) \ge 1 - (1 - 2^{-(d-k)}) 2^{-k} - C 2^{-2k}$. -/
theorem prop_lower_asymptotic :
    ∃ C > (0 : ℝ), ∀ d k j : ℕ, k ≤ d → j * 2 ^ k ≤ 2 ^ d →
      |∏ i ∈ Finset.Icc (k + 1) d, (1 - (2 : ℝ) ^ (-(i : ℤ))) -
          (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)))| ≤
        C * (2 : ℝ) ^ (-(2 * (k : ℤ))) ∧
      1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) -
        C * (2 : ℝ) ^ (-(2 * (k : ℤ))) ≤ lambdaStarLimit d (j * 2 ^ k) := by
  refine ⟨1, zero_lt_one, fun d k j hkd hjd ↦ ⟨?_, ?_⟩⟩
  · simpa using abs_prod_one_sub_sub_le hkd
  · have h1 := prop_lower hkd hjd
    have h2 : (0 : ℝ) ≤ 1 * (2 : ℝ) ^ (-(2 * (k : ℤ))) := by positivity
    linarith

/-- Non-vacuity witness at $d = 3, k = 1, j = 3$ ($s = 6 \le 8$):
$\lambda^*(3, 6) \ge 5 / 8$. -/
theorem five_eighths_le_lambdaStarLimit_three_six :
    (5 : ℝ) / 8 ≤ lambdaStarLimit 3 6 := by
  have h := prop_lower (d := 3) (k := 1) (j := 3) (by decide) (by decide)
  norm_num at h
  exact h

end LimitAndLowerBound

end Papers.arxiv_2607_25920
