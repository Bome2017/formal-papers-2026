module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Liu, Lihua Feng, Tingzeng Wu,
   "Bollobás-type inequalities for subspaces via weight invariance", arXiv:2603.25007,
   https://arxiv.org/abs/2603.25007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Defs
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.DirectSum.Homogeneous
import PaperLib.Combinatorics.SetFamily.SkewBollobas.PairBounds
import PaperLib.Combinatorics.SetFamily.SkewBollobas.Partitioned
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Algebra.DirectSum.Internal

/-!
# Skew Bollobás Systems for Direct-Sum Subspaces via Weight Invariance

This module formalizes the set-theoretic and direct-sum subspace skew Bollobás inequalities from
Section 1 and Subsection 2.1 of Zhiyi Liu, Lihua Feng, and Tingzeng Wu, *Bollobás-type
inequalities for subspaces via weight invariance* (`arXiv:2603.25007`), under standard Lean
axioms:

1. **Alon's Partitioned Skew Bollobás Theorem (`theorem_1_4`)**: uniform `r`-partitioned skew
   Bollobás set-pairs bound `Fintype.card ι ≤ ∏ k : Fin r, (a k + b k).choose (a k)`.
2. **Hegedűs–Frankl and Wu–Li–Lu–Feng Subspace Bounds (`lemma_2_2`, `theorem_2_1`)**: the
   global `2 ^ finrank ℝ V` bound for skew Bollobás subspace systems and the uniform homogeneous
   product-binomial bound across an internal direct-sum decomposition `DirectSum.IsInternal W`.
3. **Direct-Sum Skew Weight Inequality (`theorem_1_7`)**: the paper's main weight-invariance
   proof of
   `∑ i : ι, (∏ k : κ, ((a_{i,k} + b_{i,k}).choose a_{i,k} * (1 + a_{i,k} + b_{i,k})))⁻¹ ≤ 1`
   for homogeneous skew Bollobás subspace pairs `(A i, B i)` over an internal direct sum `W`,
   by splitting non-full pairs along a missing vector in `W k₀` and reducing full systems to
   `theorem_2_1` on dimension fibers.
4. **Set-Partition Corollaries (`corollary_1_8`, `theorem_1_5`)**: deduction of the sharpened
   set-partition inequality `corollary_1_8` via standard coordinate subspaces in `↥U → ℝ`,
   together with Yue's weighted inequality `theorem_1_5`.
5. **Non-vacuity witness (`exists_directSum_skewBollobas_pairs_witness`)**: a concrete strictly
   skew homogeneous system on `Fin 4 → ℝ` split as `W 0 ⊕ W 1` (`2 + 2`) with `m = 4`.

## Main declarations

- `Papers.arxiv_2603_25007.theorem_1_4`
- `Papers.arxiv_2603_25007.lemma_2_2`
- `Papers.arxiv_2603_25007.theorem_2_1`
- `Papers.arxiv_2603_25007.theorem_1_7`
- `Papers.arxiv_2603_25007.corollary_1_8`
- `Papers.arxiv_2603_25007.theorem_1_5`
- `Papers.arxiv_2603_25007.exists_directSum_skewBollobas_pairs_witness`

## Source correspondence

- `LiuZY0322.tex` (`arXiv:2603.25007`):
  - `Theorem (Alon \cite{A851})` (`LiuZY0322.tex:123-132`): `theorem_1_4`.
  - `Theorem \ref{Y26}` (`LiuZY0322.tex:146-155`): `theorem_1_5`.
  - `Theorem \ref{main}` (`LiuZY0322.tex:186-193`, proof `LiuZY0322.tex:334-448`): `theorem_1_7`.
  - `Corollary \ref{cor1}` (`LiuZY0322.tex:200-206`, deduction `LiuZY0322.tex:195-199`):
    `corollary_1_8`.
  - `Theorem \ref{adt1}` (`LiuZY0322.tex:318-324`): `theorem_2_1`.
  - `Lemma \ref{thm1}` (`LiuZY0322.tex:326-328`): `lemma_2_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_25007

open scoped Finset

section ImportedBounds

/-- **Alon's Partitioned Skew Bollobás Theorem**: if `X : Fin r → Finset α` are pairwise disjoint
blocks and `(A, B)` is an ordered skew Bollobás system supported in `Finset.univ.biUnion X` with
`#(A i ∩ X k) = a k` and `#(B i ∩ X k) = b k`, then
`Fintype.card ι ≤ ∏ k : Fin r, (a k + b k).choose (a k)`. -/
theorem theorem_1_4 {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι] {r : ℕ}
    {X : Fin r → Finset α} (hX : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    {A B : ι → Finset α} (hAX : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (hBX : ∀ i, B i ⊆ Finset.univ.biUnion X) (hskew : Finset.IsOrderedSkewBollobas A B)
    {a b : Fin r → ℕ} (hA : ∀ i k, #(A i ∩ X k) = a k) (hB : ∀ i k, #(B i ∩ X k) = b k) :
    Fintype.card ι ≤ ∏ k : Fin r, (a k + b k).choose (a k) := by
  let e := (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
  let g : Fin (Fintype.card ι) → ι := fun k ↦ (e k).1
  have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
  exact Finset.card_le_prod_choose_of_isOrderedSkewBollobas hX (fun k ↦ hAX (g k))
    (fun k ↦ hBX (g k)) (hskew.comp_strictMono hg) (fun k j ↦ hA (g k) j) (fun k j ↦ hB (g k) j)

/-- **Hegedűs–Frankl Subspace Bound**: any finite ordered skew Bollobás system `(A, B)` of
subspaces of a finite-dimensional real vector space `V` has cardinality at most
`2 ^ Module.finrank ℝ V`. -/
theorem lemma_2_2 {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [LinearOrder ι] [Fintype ι] {A B : ι → Submodule ℝ V}
    (hAB : Submodule.IsSkewBollobasSystem A B) :
    Fintype.card ι ≤ 2 ^ Module.finrank ℝ V :=
  hAB.card_le_two_pow_finrank

/-- **Wu–Li–Lu–Feng Homogeneous Direct-Sum Bound**: for an internal direct-sum decomposition
`W : κ → Submodule ℝ V` and a homogeneous skew Bollobás subspace system `(A, B)` with uniform
component dimensions `finrank ℝ ↥(A i ⊓ W k) = a k` and `finrank ℝ ↥(B i ⊓ W k) = b k`,
`Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k)`. -/
theorem theorem_2_1 {V ι κ : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [LinearOrder ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {W : κ → Submodule ℝ V} (hW : DirectSum.IsInternal W)
    {A B : ι → Submodule ℝ V} (hAB : Submodule.IsSkewBollobasSystem A B)
    (hA_hom : ∀ i, (⨆ k, A i ⊓ W k) = A i) (hB_hom : ∀ i, (⨆ k, B i ⊓ W k) = B i)
    {a b : κ → ℕ} (ha : ∀ i k, Module.finrank ℝ ↥(A i ⊓ W k) = a k)
    (hb : ∀ i k, Module.finrank ℝ ↥(B i ⊓ W k) = b k) :
    Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k) :=
  hAB.card_le_prod_choose_of_isInternal hW hA_hom hB_hom ha hb

end ImportedBounds

section DirectSumSkewPairs

/-! ### Weight and potential for homogeneous direct-sum systems -/

private noncomputable def pairWeight {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ]
    (W : κ → Submodule ℝ V) (A B : Submodule ℝ V) : ℝ :=
  (∏ k : κ, (((Module.finrank ℝ ↥(A ⊓ W k) + Module.finrank ℝ ↥(B ⊓ W k)).choose
    (Module.finrank ℝ ↥(A ⊓ W k)) : ℝ) *
    (1 + (Module.finrank ℝ ↥(A ⊓ W k) : ℝ) + (Module.finrank ℝ ↥(B ⊓ W k) : ℝ))))⁻¹

private noncomputable def totalWeight {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [Fintype κ] (W : κ → Submodule ℝ V) (A B : ι → Submodule ℝ V) : ℝ :=
  ∑ i : ι, pairWeight W (A i) (B i)

private noncomputable def pairPotential {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ]
    (W : κ → Submodule ℝ V) (A B : Submodule ℝ V) : ℕ :=
  ∏ k : κ, 2 ^ (Module.finrank ℝ ↥(A ⊓ W k) + Module.finrank ℝ ↥(B ⊓ W k))

private noncomputable def totalPotential {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [Fintype κ] (W : κ → Submodule ℝ V) (A B : ι → Submodule ℝ V) : ℕ :=
  ∑ i : ι, pairPotential W (A i) (B i)

private lemma pairPotential_pos {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ]
    (W : κ → Submodule ℝ V) (A B : Submodule ℝ V) :
    0 < pairPotential W A B :=
  Finset.prod_pos fun _ _ ↦ pow_pos (by norm_num) _

private lemma finrank_inf_add_finrank_inf_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {A B : Submodule ℝ V} (hAB : Disjoint A B) (Wk : Submodule ℝ V) :
    Module.finrank ℝ ↥(A ⊓ Wk) + Module.finrank ℝ ↥(B ⊓ Wk) ≤ Module.finrank ℝ ↥Wk := by
  have hdisj : Disjoint (A ⊓ Wk) (B ⊓ Wk) := hAB.mono inf_le_left inf_le_left
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ Wk) (B ⊓ Wk)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hdim
  rw [← hdim]
  exact Submodule.finrank_mono (sup_le inf_le_right inf_le_right)

private lemma sup_inf_lt_of_finrank_add_lt {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {A B : Submodule ℝ V} (hAB : Disjoint A B) {Wk : Submodule ℝ V}
    (hlt : Module.finrank ℝ ↥(A ⊓ Wk) + Module.finrank ℝ ↥(B ⊓ Wk) < Module.finrank ℝ ↥Wk) :
    (A ⊓ Wk) ⊔ (B ⊓ Wk) < Wk := by
  have hdisj : Disjoint (A ⊓ Wk) (B ⊓ Wk) := hAB.mono inf_le_left inf_le_left
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ Wk) (B ⊓ Wk)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hdim
  refine lt_of_le_of_ne (sup_le inf_le_right inf_le_right) fun heq ↦ ?_
  rw [heq] at hdim
  omega

private lemma sum_finrank_eq_finrank_of_isInternal {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype κ] [DecidableEq κ] {W : κ → Submodule ℝ V}
    (hW : DirectSum.IsInternal W) :
    ∑ k : κ, Module.finrank ℝ ↥(W k) = Module.finrank ℝ V := by
  let : DirectSum.Decomposition W := hW.chooseDecomposition
  rw [(DirectSum.decomposeLinearEquiv W).finrank_eq, Module.finrank_directSum]

private lemma totalPotential_le_four_pow {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [LinearOrder ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {W : κ → Submodule ℝ V} (hW : DirectSum.IsInternal W) {A B : ι → Submodule ℝ V}
    (hAB : Submodule.IsSkewBollobasSystem A B) :
    totalPotential W A B ≤ 4 ^ Module.finrank ℝ V := by
  have hsum_dim := sum_finrank_eq_finrank_of_isInternal hW
  have hpair_le : ∀ i : ι, pairPotential W (A i) (B i) ≤ 2 ^ Module.finrank ℝ V := by
    intro i
    calc
      pairPotential W (A i) (B i)
        = ∏ k : κ, 2 ^ (Module.finrank ℝ ↥(A i ⊓ W k) + Module.finrank ℝ ↥(B i ⊓ W k)) := rfl
      _ ≤ ∏ k : κ, 2 ^ Module.finrank ℝ ↥(W k) :=
          Finset.prod_le_prod fun k _ ↦
            Nat.pow_le_pow_right (by omega)
              (finrank_inf_add_finrank_inf_le (hAB.disjoint i) (W k))
      _ = 2 ^ ∑ k : κ, Module.finrank ℝ ↥(W k) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ Module.finrank ℝ V := by rw [hsum_dim]
  calc
    totalPotential W A B
      ≤ ∑ _i : ι, 2 ^ Module.finrank ℝ V := Finset.sum_le_sum fun i _ ↦ hpair_le i
    _ = Fintype.card ι * 2 ^ Module.finrank ℝ V := by simp
    _ ≤ 2 ^ Module.finrank ℝ V * 2 ^ Module.finrank ℝ V :=
        Nat.mul_le_mul_right _ (lemma_2_2 hAB)
    _ = (2 * 2) ^ Module.finrank ℝ V := (mul_pow 2 2 _).symm
    _ = 4 ^ Module.finrank ℝ V := by norm_num

/-! ### Full-system reduction to `theorem_2_1` on dimension fibers -/

private lemma sum_pairWeight_le_one_of_full {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [LinearOrder ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {W : κ → Submodule ℝ V} (hW : DirectSum.IsInternal W) {A B : ι → Submodule ℝ V}
    (hAB : Submodule.IsSkewBollobasSystem A B)
    (hA_hom : ∀ i, (⨆ k, A i ⊓ W k) = A i) (hB_hom : ∀ i, (⨆ k, B i ⊓ W k) = B i)
    (hfull : ∀ i k,
      Module.finrank ℝ ↥(A i ⊓ W k) + Module.finrank ℝ ↥(B i ⊓ W k) = Module.finrank ℝ ↥(W k)) :
    totalWeight W A B ≤ 1 := by
  classical
  let n : κ → ℕ := fun k ↦ Module.finrank ℝ ↥(W k)
  let g : ι → (κ → ℕ) := fun i k ↦ Module.finrank ℝ ↥(A i ⊓ W k)
  let box : Finset (κ → ℕ) := Fintype.piFinset fun k ↦ Finset.range (n k + 1)
  let fiber (a : κ → ℕ) : Finset ι := Finset.univ.filter fun i ↦ g i = a
  let cW : ℝ := ∏ k : κ, (1 + (n k : ℝ))⁻¹
  have hcW_nonneg : 0 ≤ cW := Finset.prod_nonneg fun k _ ↦ by positivity
  have hmaps : ∀ i ∈ (Finset.univ : Finset ι), g i ∈ box := by
    intro i _
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_range]
    have hk := hfull i k
    dsimp only [g, n]
    omega
  have ha_le_box : ∀ a ∈ box, ∀ k : κ, a k ≤ n k := by
    intro a ha k
    rw [Fintype.mem_piFinset] at ha
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (ha k))
  have hfiber_card : ∀ a ∈ box, (fiber a).card ≤ ∏ k : κ, (n k).choose (a k) := by
    intro a ha
    have ha_le := ha_le_box a ha
    let A' : ↥(fiber a) → Submodule ℝ V := fun i ↦ A i.1
    let B' : ↥(fiber a) → Submodule ℝ V := fun i ↦ B i.1
    have he_mono : StrictMono (Subtype.val : ↥(fiber a) → ι) := fun _ _ h ↦ h
    have hAB' : Submodule.IsSkewBollobasSystem A' B' := hAB.comp_strictMono he_mono
    have ha' : ∀ (i : ↥(fiber a)) (k : κ), Module.finrank ℝ ↥(A' i ⊓ W k) = a k := by
      intro i k
      exact congrFun (Finset.mem_filter.mp i.2).2 k
    have hb' : ∀ (i : ↥(fiber a)) (k : κ), Module.finrank ℝ ↥(B' i ⊓ W k) = n k - a k := by
      intro i k
      have hk := hfull i.1 k
      have hak := ha' i k
      dsimp only [A'] at hak
      dsimp only [B', n]
      omega
    have hbd := theorem_2_1 hW hAB' (fun i ↦ hA_hom i.1) (fun i ↦ hB_hom i.1) ha' hb'
    rw [Fintype.card_coe] at hbd
    refine hbd.trans_eq (Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [Nat.add_sub_cancel' (ha_le k)]
  have hweight_eq : ∀ a ∈ box, ∀ i ∈ fiber a,
      pairWeight W (A i) (B i) = cW * (∏ k : κ, ((n k).choose (a k) : ℝ))⁻¹ := by
    intro a _ i hi
    have hgi : g i = a := (Finset.mem_filter.mp hi).2
    have ha : ∀ k, Module.finrank ℝ ↥(A i ⊓ W k) = a k := fun k ↦ congrFun hgi k
    have hsum : ∀ k, Module.finrank ℝ ↥(A i ⊓ W k) + Module.finrank ℝ ↥(B i ⊓ W k) = n k :=
      fun k ↦ hfull i k
    have hterm : ∀ k : κ,
        ((Module.finrank ℝ ↥(A i ⊓ W k) + Module.finrank ℝ ↥(B i ⊓ W k)).choose
          (Module.finrank ℝ ↥(A i ⊓ W k)) : ℝ) *
          (1 + (Module.finrank ℝ ↥(A i ⊓ W k) : ℝ) +
            (Module.finrank ℝ ↥(B i ⊓ W k) : ℝ)) =
        (1 + (n k : ℝ)) * ((n k).choose (a k) : ℝ) := by
      intro k
      have hsum_r : (Module.finrank ℝ ↥(A i ⊓ W k) : ℝ) +
          (Module.finrank ℝ ↥(B i ⊓ W k) : ℝ) = (n k : ℝ) := by
        exact_mod_cast hsum k
      rw [hsum k, add_assoc, hsum_r, ha k, mul_comm]
    simp only [pairWeight, cW]
    rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_mul_distrib, mul_inv,
      Finset.prod_inv_distrib]
  have hfiber_sum_le : ∀ a ∈ box,
      ∑ i ∈ fiber a, pairWeight W (A i) (B i) ≤ cW := by
    intro a ha
    have hprod_pos : 0 < ∏ k : κ, ((n k).choose (a k) : ℝ) := by
      refine Finset.prod_pos fun k _ ↦ ?_
      exact Nat.cast_pos.mpr (Nat.choose_pos (ha_le_box a ha k))
    calc
      ∑ i ∈ fiber a, pairWeight W (A i) (B i)
        = ∑ _i ∈ fiber a, cW * (∏ k : κ, ((n k).choose (a k) : ℝ))⁻¹ :=
          Finset.sum_congr rfl fun i hi ↦ hweight_eq a ha i hi
      _ = ((fiber a).card : ℝ) * (cW * (∏ k : κ, ((n k).choose (a k) : ℝ))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = cW * (((fiber a).card : ℝ) * (∏ k : κ, ((n k).choose (a k) : ℝ))⁻¹) := by ring
      _ ≤ cW * ((∏ k : κ, ((n k).choose (a k) : ℝ)) *
            (∏ k : κ, ((n k).choose (a k) : ℝ))⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ hcW_nonneg
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hprod_pos.le)
          exact_mod_cast hfiber_card a ha
      _ = cW * 1 := by rw [mul_inv_cancel₀ hprod_pos.ne']
      _ = cW := mul_one cW
  calc
    totalWeight W A B
      = ∑ a ∈ box, ∑ i ∈ fiber a, pairWeight W (A i) (B i) := by
        simpa [totalWeight, fiber] using
          (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := box) (g := g) hmaps
            (fun i ↦ pairWeight W (A i) (B i))).symm
    _ ≤ ∑ _a ∈ box, cW := Finset.sum_le_sum fun a ha ↦ hfiber_sum_le a ha
    _ = (box.card : ℝ) * cW := by simp [nsmul_eq_mul]
    _ = (∏ k : κ, (1 + (n k : ℝ))) * ∏ k : κ, (1 + (n k : ℝ))⁻¹ := by
        rw [Fintype.card_piFinset]
        push_cast [box]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Finset.card_range]
        push_cast
        ring
    _ = ∏ k : κ, ((1 + (n k : ℝ)) * (1 + (n k : ℝ))⁻¹) := (Finset.prod_mul_distrib).symm
    _ = 1 := by
        refine Finset.prod_eq_one fun k _ ↦ ?_
        have hpos : (0 : ℝ) < 1 + (n k : ℝ) := by positivity
        exact mul_inv_cancel₀ hpos.ne'

/-! ### Splitting a non-full pair and weight/potential invariance -/

private lemma disjoint_sup_span_left {V κ : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq κ]
    {W : κ → Submodule ℝ V} [DirectSum.Decomposition W] {A B : Submodule ℝ V}
    (hAB : Disjoint A B) (hA : DirectSum.SetLike.IsHomogeneous W A)
    (hB : DirectSum.SetLike.IsHomogeneous W B) {k₀ : κ} {x : V} (hxW : x ∈ W k₀)
    (hx_not : x ∉ (A ⊓ W k₀) ⊔ (B ⊓ W k₀)) :
    Disjoint (A ⊔ Submodule.span ℝ {x}) B := by
  rw [Submodule.disjoint_def]
  intro y hyA hyB
  rcases Submodule.mem_sup.mp hyA with ⟨a, ha, z, hz, rfl⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
  have hcomp_eq :
      (DirectSum.decompose W (a + c • x) k₀ : V) =
        (DirectSum.decompose W a k₀ : V) + c • x := by
    rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
      DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul,
      DirectSum.decompose_of_mem_same W hxW]
  have hc_zero : c = 0 := by
    by_contra hc
    have hmem_sup : c • x ∈ (A ⊓ W k₀) ⊔ (B ⊓ W k₀) := by
      have hleft : (DirectSum.decompose W a k₀ : V) ∈ A ⊓ W k₀ :=
        ⟨hA k₀ ha, (DirectSum.decompose W a k₀).2⟩
      have hright : (DirectSum.decompose W (a + c • x) k₀ : V) ∈ B ⊓ W k₀ :=
        ⟨hB k₀ hyB, (DirectSum.decompose W (a + c • x) k₀).2⟩
      have hsub : c • x =
          (DirectSum.decompose W (a + c • x) k₀ : V) - (DirectSum.decompose W a k₀ : V) := by
        rw [hcomp_eq, add_sub_cancel_left]
      rw [hsub]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hright) (Submodule.mem_sup_left hleft)
    have hx_mem : x ∈ (A ⊓ W k₀) ⊔ (B ⊓ W k₀) := by
      simpa [hc] using ((A ⊓ W k₀) ⊔ (B ⊓ W k₀)).smul_mem c⁻¹ hmem_sup
    exact hx_not hx_mem
  subst hc_zero
  simp only [zero_smul, add_zero] at hyB ⊢
  exact (Submodule.disjoint_def.mp hAB) a ha hyB

private lemma sup_span_inf_eq_self {V κ : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq κ]
    {W : κ → Submodule ℝ V} [DirectSum.Decomposition W] {S : Submodule ℝ V}
    (hS : DirectSum.SetLike.IsHomogeneous W S) {k₀ k : κ} {x : V} (hxW : x ∈ W k₀)
    (hk : k ≠ k₀) :
    (S ⊔ Submodule.span ℝ {x}) ⊓ W k = S ⊓ W k := by
  refine le_antisymm ?_ (inf_le_inf_right _ le_sup_left)
  rintro y ⟨hy_sup, hyW⟩
  refine ⟨?_, hyW⟩
  rcases Submodule.mem_sup.mp hy_sup with ⟨s, hs, z, hz, rfl⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
  have hcomp_y : (DirectSum.decompose W (s + c • x) k : V) = s + c • x := by
    rw [DirectSum.decompose_of_mem_same W hyW]
  have hcomp_x : (DirectSum.decompose W x k : V) = 0 := by
    rw [DirectSum.decompose_of_mem_ne W hxW hk.symm]
  have hcomp_s : (DirectSum.decompose W s k : V) ∈ S := hS k hs
  rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
    DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, hcomp_x, smul_zero,
    add_zero] at hcomp_y
  exact hcomp_y ▸ hcomp_s

private lemma sup_span_inf_eq_sup {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S Wk : Submodule ℝ V} {x : V} (hxW : x ∈ Wk) :
    (S ⊔ Submodule.span ℝ {x}) ⊓ Wk = (S ⊓ Wk) ⊔ Submodule.span ℝ {x} := by
  have hL : Submodule.span ℝ {x} ≤ Wk := (Submodule.span_singleton_le_iff_mem _ _).mpr hxW
  refine le_antisymm ?_ (le_inf (sup_le (inf_le_left.trans le_sup_left) le_sup_right)
    (sup_le inf_le_right hL))
  rintro y ⟨hy_sup, hyW⟩
  rcases Submodule.mem_sup.mp hy_sup with ⟨s, hs, z, hz, rfl⟩
  have hzW : z ∈ Wk := hL hz
  have hsW : s ∈ Wk := by
    simpa only [add_sub_cancel_right] using Wk.sub_mem hyW hzW
  exact Submodule.add_mem_sup ⟨hs, hsW⟩ hz

private lemma finrank_sup_span_inf_eq_add_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {S Wk : Submodule ℝ V} {x : V} (hxW : x ∈ Wk)
    (hx_not : x ∉ S ⊓ Wk) :
    Module.finrank ℝ ↥((S ⊔ Submodule.span ℝ {x}) ⊓ Wk) =
      Module.finrank ℝ ↥(S ⊓ Wk) + 1 := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ (S ⊓ Wk).zero_mem)
  have hdisj : Disjoint (S ⊓ Wk) (Submodule.span ℝ {x}) :=
    Submodule.disjoint_span_singleton_of_notMem hx_not
  rw [sup_span_inf_eq_sup hxW]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ Wk) (Submodule.span ℝ {x})
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton hx0] at hdim
  exact hdim

private lemma pairWeight_step_add {a b : ℕ} :
    (((a + 1 + b).choose (a + 1) : ℝ) * (1 + ((a + 1 : ℕ) : ℝ) + (b : ℝ)))⁻¹ +
      (((a + (b + 1)).choose a : ℝ) * (1 + (a : ℝ) + ((b + 1 : ℕ) : ℝ)))⁻¹ =
        (((a + b).choose a : ℝ) * (1 + (a : ℝ) + (b : ℝ)))⁻¹ := by
  have hchoose_pos : (0 : ℝ) < ((a + b).choose a : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
  have h1 : (a + 1 : ℝ) * ((a + 1 + b).choose (a + 1) : ℝ) =
      ((a + b : ℝ) + 1) * ((a + b).choose a : ℝ) := by
    have hn : (a + b + 1) * (a + b).choose a = (a + b + 1).choose (a + 1) * (a + 1) :=
      Nat.add_one_mul_choose_eq (a + b) a
    have hnat : (a + 1) * (a + 1 + b).choose (a + 1) = (a + b + 1) * (a + b).choose a := by
      rw [add_right_comm a 1 b, mul_comm, ← hn]
    exact_mod_cast hnat
  have h2 : (b + 1 : ℝ) * ((a + (b + 1)).choose a : ℝ) =
      ((a + b : ℝ) + 1) * ((a + b).choose a : ℝ) := by
    have hn : (a + b + 1) * (a + b).choose b = (a + b + 1).choose (b + 1) * (b + 1) :=
      Nat.add_one_mul_choose_eq (a + b) b
    have hsymm : (a + (b + 1)).choose a = (a + b + 1).choose (b + 1) := by
      rw [Nat.choose_symm_add, add_assoc]
    have hnat : (b + 1) * (a + (b + 1)).choose a = (a + b + 1) * (a + b).choose a := by
      rw [hsymm, mul_comm, ← hn, Nat.choose_symm_add]
    exact_mod_cast hnat
  have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
  have hb1 : (b + 1 : ℝ) ≠ 0 := by positivity
  have hab1 : (a + b : ℝ) + 1 ≠ 0 := by positivity
  have hab2 : (a + b : ℝ) + 2 ≠ 0 := by positivity
  have hc1 : ((a + 1 + b).choose (a + 1) : ℝ) =
      ((a + b : ℝ) + 1) * ((a + b).choose a : ℝ) / (a + 1 : ℝ) :=
    eq_div_of_mul_eq ha1 (by linarith)
  have hc2 : ((a + (b + 1)).choose a : ℝ) =
      ((a + b : ℝ) + 1) * ((a + b).choose a : ℝ) / (b + 1 : ℝ) :=
    eq_div_of_mul_eq hb1 (by linarith)
  rw [hc1, hc2]
  push_cast
  field_simp [hchoose_pos.ne', ha1, hb1, hab1, hab2]
  ring

private structure PairSplitIdx {ι : Type*} (i₀ : ι) where
  val : ι ×ₗ Bool
  prop : (ofLex val).1 = i₀ ∨ (ofLex val).2 = false

private lemma PairSplitIdx.ext {ι : Type*} {i₀ : ι} {p q : PairSplitIdx i₀} (h : p.val = q.val) :
    p = q := by
  cases p
  cases q
  cases h
  rfl

private local instance instLinearOrderPairSplitIdx {ι : Type*} [LinearOrder ι] (i₀ : ι) :
    LinearOrder (PairSplitIdx i₀) :=
  LinearOrder.lift' PairSplitIdx.val fun _ _ ↦ PairSplitIdx.ext

private noncomputable def pairSplitEquiv {ι : Type*} (i₀ : ι) :
    Bool ⊕ { i : ι // i ≠ i₀ } ≃ PairSplitIdx i₀ := by
  classical
  exact
    { toFun := fun s ↦ match s with
        | Sum.inl b => ⟨toLex (i₀, b), Or.inl rfl⟩
        | Sum.inr j => ⟨toLex (j.1, false), Or.inr rfl⟩
      invFun := fun q ↦
        if h : (ofLex q.val).1 = i₀ then Sum.inl (ofLex q.val).2
        else Sum.inr ⟨(ofLex q.val).1, h⟩
      left_inv := fun s ↦ by
        rcases s with b | ⟨j, hj⟩
        · simp
        · simp [hj]
      right_inv := fun q ↦ by
        rcases q with ⟨⟨i, b⟩, hq⟩
        dsimp
        split_ifs with h
        · subst h
          rfl
        · rcases hq with h1 | h2
          · exact False.elim (h h1)
          · apply PairSplitIdx.ext
            exact congrArg toLex (Prod.ext rfl h2.symm) }

private noncomputable local instance instFintypePairSplitIdx {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i₀ : ι) : Fintype (PairSplitIdx i₀) :=
  Fintype.ofEquiv _ (pairSplitEquiv i₀)

private noncomputable def unitEquiv {ι : Type*} (i₀ : ι) : Unit ⊕ { i : ι // i ≠ i₀ } ≃ ι := by
  classical
  exact
    { toFun := fun s ↦ match s with
        | Sum.inl () => i₀
        | Sum.inr j => j.1
      invFun := fun i ↦ if h : i = i₀ then Sum.inl () else Sum.inr ⟨i, h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨j, hj⟩
        · simp
        · simp [hj]
      right_inv := fun i ↦ by
        dsimp
        split_ifs with h
        · exact h.symm
        · rfl }

private def splitA {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
    (A : ι → Submodule ℝ V) (i₀ : ι) (L : Submodule ℝ V) (q : PairSplitIdx i₀) :
    Submodule ℝ V :=
  if (ofLex q.val).1 = i₀ ∧ (ofLex q.val).2 = false then A i₀ ⊔ L else A (ofLex q.val).1

private def splitB {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
    (B : ι → Submodule ℝ V) (i₀ : ι) (L : Submodule ℝ V) (q : PairSplitIdx i₀) :
    Submodule ℝ V :=
  if (ofLex q.val).1 = i₀ ∧ (ofLex q.val).2 = true then B i₀ ⊔ L else B (ofLex q.val).1

private lemma splitA_ge {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
    (A : ι → Submodule ℝ V) (i₀ : ι) (L : Submodule ℝ V) (q : PairSplitIdx i₀) :
    A (ofLex q.val).1 ≤ splitA A i₀ L q := by
  simp only [splitA]
  split_ifs with h
  · rw [h.1]
    exact le_sup_left
  · exact le_rfl

private lemma splitB_ge {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
    (B : ι → Submodule ℝ V) (i₀ : ι) (L : Submodule ℝ V) (q : PairSplitIdx i₀) :
    B (ofLex q.val).1 ≤ splitB B i₀ L q := by
  simp only [splitB]
  split_ifs with h
  · rw [h.1]
    exact le_sup_left
  · exact le_rfl

private lemma split_isSkewBollobasSystem {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [LinearOrder ι] [DecidableEq κ] {W : κ → Submodule ℝ V} [DirectSum.Decomposition W]
    {A B : ι → Submodule ℝ V} (hAB : Submodule.IsSkewBollobasSystem A B)
    (hA_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (A i))
    (hB_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (B i))
    {i₀ : ι} {k₀ : κ} {x : V} (hxW : x ∈ W k₀)
    (hx_not : x ∉ (A i₀ ⊓ W k₀) ⊔ (B i₀ ⊓ W k₀)) :
    Submodule.IsSkewBollobasSystem
      (splitA A i₀ (Submodule.span ℝ {x})) (splitB B i₀ (Submodule.span ℝ {x})) := by
  classical
  refine Submodule.isSkewBollobasSystem_iff.2 ⟨fun q ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩
  · simp only [splitA, splitB]
    split_ifs with h1 h2 h3
    · exact False.elim (Bool.false_ne_true (h1.2.symm.trans h2.2))
    · rw [h1.1]
      exact disjoint_sup_span_left (hAB.disjoint i₀) (hA_hom i₀) (hB_hom i₀) hxW hx_not
    · rw [h3.1, disjoint_comm]
      have hx_not' : x ∉ (B i₀ ⊓ W k₀) ⊔ (A i₀ ⊓ W k₀) := by rwa [sup_comm]
      exact disjoint_sup_span_left (hAB.disjoint i₀).symm (hB_hom i₀) (hA_hom i₀) hxW hx_not'
    · exact hAB.disjoint (ofLex q.val).1
  · have hlt : q₁.val < q₂.val := hq
    rw [Prod.Lex.lt_iff] at hlt
    rcases hlt with hfst | ⟨hfst, hsnd⟩
    · exact fun hdisj ↦ hAB.not_disjoint hfst
        (hdisj.mono (splitA_ge A i₀ _ q₁) (splitB_ge B i₀ _ q₂))
    · have h12 : (ofLex q₁.val).2 = false ∧ (ofLex q₂.val).2 = true := by
        cases h1 : (ofLex q₁.val).2 <;> cases h2 : (ofLex q₂.val).2 <;> rw [h1, h2] at hsnd
        · exact False.elim (by revert hsnd; decide)
        · exact ⟨rfl, rfl⟩
        · exact False.elim (by revert hsnd; decide)
        · exact False.elim (by revert hsnd; decide)
      obtain ⟨hb₁, hb₂⟩ := h12
      have hi₂ : (ofLex q₂.val).1 = i₀ := by
        rcases q₂.prop with h | h
        · exact h
        · exact False.elim (Bool.false_ne_true (h.symm.trans hb₂))
      have hi₁ : (ofLex q₁.val).1 = i₀ := hfst.trans hi₂
      have hxA : x ∈ splitA A i₀ (Submodule.span ℝ {x}) q₁ := by
        simp only [splitA, hi₁, hb₁, and_self, ite_true]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hxB : x ∈ splitB B i₀ (Submodule.span ℝ {x}) q₂ := by
        simp only [splitB, hi₂, hb₂, and_self, ite_true]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ ((A i₀ ⊓ W k₀) ⊔ (B i₀ ⊓ W k₀)).zero_mem)
      intro hdisj
      exact hx0 ((Submodule.mem_bot ℝ).mp (disjoint_iff.mp hdisj ▸ ⟨hxA, hxB⟩))

private lemma split_isHomogeneous {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [DecidableEq ι] [DecidableEq κ] {W : κ → Submodule ℝ V} [DirectSum.Decomposition W]
    {A B : ι → Submodule ℝ V}
    (hA_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (A i))
    (hB_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (B i))
    {i₀ : ι} {k₀ : κ} {x : V} (hxW : x ∈ W k₀) :
    (∀ q : PairSplitIdx i₀,
      (⨆ k, splitA A i₀ (Submodule.span ℝ {x}) q ⊓ W k) =
        splitA A i₀ (Submodule.span ℝ {x}) q) ∧
    (∀ q : PairSplitIdx i₀,
      (⨆ k, splitB B i₀ (Submodule.span ℝ {x}) q ⊓ W k) =
        splitB B i₀ (Submodule.span ℝ {x}) q) := by
  have hxL : DirectSum.SetLike.IsHomogeneous W (Submodule.span ℝ {x}) :=
    Submodule.isHomogeneous_span fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy
      exact ⟨k₀, hy ▸ hxW⟩
  refine ⟨fun q ↦ (Submodule.isHomogeneous_iff_iSup_inf_eq W _).mp ?_,
    fun q ↦ (Submodule.isHomogeneous_iff_iSup_inf_eq W _).mp ?_⟩
  · simp only [splitA]
    split_ifs
    · exact Submodule.IsHomogeneous.sup (hA_hom i₀) hxL
    · exact hA_hom _
  · simp only [splitB]
    split_ifs
    · exact Submodule.IsHomogeneous.sup (hB_hom i₀) hxL
    · exact hB_hom _

private lemma pairWeight_split_add {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype κ] [DecidableEq κ] {W : κ → Submodule ℝ V}
    [DirectSum.Decomposition W] {A B : Submodule ℝ V} {k₀ : κ} {x : V} (hxW : x ∈ W k₀)
    (hx_not : x ∉ (A ⊓ W k₀) ⊔ (B ⊓ W k₀)) (hA : DirectSum.SetLike.IsHomogeneous W A)
    (hB : DirectSum.SetLike.IsHomogeneous W B) :
    pairWeight W (A ⊔ Submodule.span ℝ {x}) B + pairWeight W A (B ⊔ Submodule.span ℝ {x}) =
      pairWeight W A B := by
  let L := Submodule.span ℝ {x}
  have hx_notA : x ∉ A ⊓ W k₀ := fun h ↦ hx_not (Submodule.mem_sup_left h)
  have hx_notB : x ∉ B ⊓ W k₀ := fun h ↦ hx_not (Submodule.mem_sup_right h)
  let f (S T : Submodule ℝ V) (k : κ) : ℝ :=
    ((Module.finrank ℝ ↥(S ⊓ W k) + Module.finrank ℝ ↥(T ⊓ W k)).choose
      (Module.finrank ℝ ↥(S ⊓ W k)) : ℝ) *
      (1 + (Module.finrank ℝ ↥(S ⊓ W k) : ℝ) + (Module.finrank ℝ ↥(T ⊓ W k) : ℝ))
  have hf_L_ne : ∀ k ∈ Finset.univ.erase k₀, f (A ⊔ L) B k = f A B k := by
    intro k hk
    have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    dsimp only [f, L]
    rw [sup_span_inf_eq_self hA hxW hne]
  have hf_R_ne : ∀ k ∈ Finset.univ.erase k₀, f A (B ⊔ L) k = f A B k := by
    intro k hk
    have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    dsimp only [f, L]
    rw [sup_span_inf_eq_self hB hxW hne]
  let P : ℝ := ∏ k ∈ Finset.univ.erase k₀, f A B k
  have hPL : pairWeight W (A ⊔ L) B = (f (A ⊔ L) B k₀)⁻¹ * P⁻¹ := by
    simp only [pairWeight, f]
    rw [← Finset.mul_prod_erase Finset.univ (f (A ⊔ L) B) (Finset.mem_univ k₀),
      Finset.prod_congr rfl hf_L_ne, mul_inv, mul_comm]
  have hPR : pairWeight W A (B ⊔ L) = (f A (B ⊔ L) k₀)⁻¹ * P⁻¹ := by
    simp only [pairWeight, f]
    rw [← Finset.mul_prod_erase Finset.univ (f A (B ⊔ L)) (Finset.mem_univ k₀),
      Finset.prod_congr rfl hf_R_ne, mul_inv, mul_comm]
  have hP0 : pairWeight W A B = (f A B k₀)⁻¹ * P⁻¹ := by
    simp only [pairWeight, f]
    rw [← Finset.mul_prod_erase Finset.univ (f A B) (Finset.mem_univ k₀), mul_inv, mul_comm]
  have hfL0 : f (A ⊔ L) B k₀ =
      (((Module.finrank ℝ ↥(A ⊓ W k₀) + 1 + Module.finrank ℝ ↥(B ⊓ W k₀)).choose
        (Module.finrank ℝ ↥(A ⊓ W k₀) + 1) : ℝ) *
        (1 + ((Module.finrank ℝ ↥(A ⊓ W k₀) + 1 : ℕ) : ℝ) +
          (Module.finrank ℝ ↥(B ⊓ W k₀) : ℝ))) := by
    dsimp only [f, L]
    rw [finrank_sup_span_inf_eq_add_one hxW hx_notA]
  have hfR0 : f A (B ⊔ L) k₀ =
      (((Module.finrank ℝ ↥(A ⊓ W k₀) + (Module.finrank ℝ ↥(B ⊓ W k₀) + 1)).choose
        (Module.finrank ℝ ↥(A ⊓ W k₀)) : ℝ) *
        (1 + (Module.finrank ℝ ↥(A ⊓ W k₀) : ℝ) +
          ((Module.finrank ℝ ↥(B ⊓ W k₀) + 1 : ℕ) : ℝ))) := by
    dsimp only [f, L]
    rw [finrank_sup_span_inf_eq_add_one hxW hx_notB]
  rw [hPL, hPR, hP0, ← add_mul, hfL0, hfR0, pairWeight_step_add]

private lemma pairPotential_split_add {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype κ] [DecidableEq κ] {W : κ → Submodule ℝ V}
    [DirectSum.Decomposition W] {A B : Submodule ℝ V} {k₀ : κ} {x : V} (hxW : x ∈ W k₀)
    (hx_not : x ∉ (A ⊓ W k₀) ⊔ (B ⊓ W k₀)) (hA : DirectSum.SetLike.IsHomogeneous W A)
    (hB : DirectSum.SetLike.IsHomogeneous W B) :
    pairPotential W (A ⊔ Submodule.span ℝ {x}) B + pairPotential W A (B ⊔ Submodule.span ℝ {x}) =
      4 * pairPotential W A B := by
  let L := Submodule.span ℝ {x}
  have hx_notA : x ∉ A ⊓ W k₀ := fun h ↦ hx_not (Submodule.mem_sup_left h)
  have hx_notB : x ∉ B ⊓ W k₀ := fun h ↦ hx_not (Submodule.mem_sup_right h)
  let g (S T : Submodule ℝ V) (k : κ) : ℕ :=
    2 ^ (Module.finrank ℝ ↥(S ⊓ W k) + Module.finrank ℝ ↥(T ⊓ W k))
  have hg_L_ne : ∀ k ∈ Finset.univ.erase k₀, g (A ⊔ L) B k = g A B k := by
    intro k hk
    have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    dsimp only [g, L]
    rw [sup_span_inf_eq_self hA hxW hne]
  have hg_R_ne : ∀ k ∈ Finset.univ.erase k₀, g A (B ⊔ L) k = g A B k := by
    intro k hk
    have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    dsimp only [g, L]
    rw [sup_span_inf_eq_self hB hxW hne]
  let P : ℕ := ∏ k ∈ Finset.univ.erase k₀, g A B k
  have hPL : pairPotential W (A ⊔ L) B = g (A ⊔ L) B k₀ * P := by
    simp only [pairPotential, g]
    rw [← Finset.mul_prod_erase Finset.univ (g (A ⊔ L) B) (Finset.mem_univ k₀),
      Finset.prod_congr rfl hg_L_ne]
  have hPR : pairPotential W A (B ⊔ L) = g A (B ⊔ L) k₀ * P := by
    simp only [pairPotential, g]
    rw [← Finset.mul_prod_erase Finset.univ (g A (B ⊔ L)) (Finset.mem_univ k₀),
      Finset.prod_congr rfl hg_R_ne]
  have hP0 : pairPotential W A B = g A B k₀ * P := by
    simp only [pairPotential, g]
    rw [← Finset.mul_prod_erase Finset.univ (g A B) (Finset.mem_univ k₀)]
  have hgL0 : g (A ⊔ L) B k₀ = 2 * g A B k₀ := by
    dsimp only [g, L]
    rw [finrank_sup_span_inf_eq_add_one hxW hx_notA, add_right_comm, pow_succ']
  have hgR0 : g A (B ⊔ L) k₀ = 2 * g A B k₀ := by
    dsimp only [g, L]
    rw [finrank_sup_span_inf_eq_add_one hxW hx_notB, ← add_assoc, pow_succ']
  rw [hPL, hPR, hP0, hgL0, hgR0]
  ring

private lemma totalWeight_split {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : κ → Submodule ℝ V} [DirectSum.Decomposition W] {A B : ι → Submodule ℝ V}
    (hA_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (A i))
    (hB_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (B i))
    {i₀ : ι} {k₀ : κ} {x : V} (hxW : x ∈ W k₀)
    (hx_not : x ∉ (A i₀ ⊓ W k₀) ⊔ (B i₀ ⊓ W k₀)) :
    totalWeight W (splitA A i₀ (Submodule.span ℝ {x})) (splitB B i₀ (Submodule.span ℝ {x})) =
      totalWeight W A B := by
  classical
  let L := Submodule.span ℝ {x}
  have h1 : totalWeight W (splitA A i₀ L) (splitB B i₀ L) =
      (pairWeight W (A i₀ ⊔ L) (B i₀) + pairWeight W (A i₀) (B i₀ ⊔ L)) +
        ∑ j : { i : ι // i ≠ i₀ }, pairWeight W (A j.1) (B j.1) := by
    rw [totalWeight, ← Fintype.sum_equiv (pairSplitEquiv i₀)
      (fun s ↦ pairWeight W (splitA A i₀ L (pairSplitEquiv i₀ s))
        (splitB B i₀ L (pairSplitEquiv i₀ s)))
      (fun q ↦ pairWeight W (splitA A i₀ L q) (splitB B i₀ L q)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    congr 1
    · rw [add_comm]
      congr 1
      · simp [pairSplitEquiv, splitA, splitB]
      · simp [pairSplitEquiv, splitA, splitB]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [pairSplitEquiv, splitA, splitB, j.2]
  have h2 : totalWeight W A B =
      pairWeight W (A i₀) (B i₀) + ∑ j : { i : ι // i ≠ i₀ }, pairWeight W (A j.1) (B j.1) := by
    rw [totalWeight, ← Fintype.sum_equiv (unitEquiv i₀)
      (fun s ↦ pairWeight W (A (unitEquiv i₀ s)) (B (unitEquiv i₀ s)))
      (fun i ↦ pairWeight W (A i) (B i)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    rfl
  rw [h1, h2, pairWeight_split_add hxW hx_not (hA_hom i₀) (hB_hom i₀)]

private lemma totalPotential_lt_split {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : κ → Submodule ℝ V} [DirectSum.Decomposition W] {A B : ι → Submodule ℝ V}
    (hA_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (A i))
    (hB_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (B i))
    {i₀ : ι} {k₀ : κ} {x : V} (hxW : x ∈ W k₀)
    (hx_not : x ∉ (A i₀ ⊓ W k₀) ⊔ (B i₀ ⊓ W k₀)) :
    totalPotential W A B + 3 ≤
      totalPotential W (splitA A i₀ (Submodule.span ℝ {x}))
        (splitB B i₀ (Submodule.span ℝ {x})) := by
  classical
  let L := Submodule.span ℝ {x}
  have h1 : totalPotential W (splitA A i₀ L) (splitB B i₀ L) =
      (pairPotential W (A i₀ ⊔ L) (B i₀) + pairPotential W (A i₀) (B i₀ ⊔ L)) +
        ∑ j : { i : ι // i ≠ i₀ }, pairPotential W (A j.1) (B j.1) := by
    rw [totalPotential, ← Fintype.sum_equiv (pairSplitEquiv i₀)
      (fun s ↦ pairPotential W (splitA A i₀ L (pairSplitEquiv i₀ s))
        (splitB B i₀ L (pairSplitEquiv i₀ s)))
      (fun q ↦ pairPotential W (splitA A i₀ L q) (splitB B i₀ L q)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    congr 1
    · rw [add_comm]
      congr 1
      · simp [pairSplitEquiv, splitA, splitB]
      · simp [pairSplitEquiv, splitA, splitB]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [pairSplitEquiv, splitA, splitB, j.2]
  have h2 : totalPotential W A B =
      pairPotential W (A i₀) (B i₀) +
        ∑ j : { i : ι // i ≠ i₀ }, pairPotential W (A j.1) (B j.1) := by
    rw [totalPotential, ← Fintype.sum_equiv (unitEquiv i₀)
      (fun s ↦ pairPotential W (A (unitEquiv i₀ s)) (B (unitEquiv i₀ s)))
      (fun i ↦ pairPotential W (A i) (B i)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    rfl
  rw [h1, h2, pairPotential_split_add hxW hx_not (hA_hom i₀) (hB_hom i₀)]
  have hpos := pairPotential_pos W (A i₀) (B i₀)
  omega

private lemma directSum_skew_aux {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype κ] [DecidableEq κ] {W : κ → Submodule ℝ V}
    (hW : DirectSum.IsInternal W) :
    ∀ gap : ℕ, ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (A B : ι → Submodule ℝ V),
      Submodule.IsSkewBollobasSystem A B →
      (∀ i, (⨆ k, A i ⊓ W k) = A i) →
      (∀ i, (⨆ k, B i ⊓ W k) = B i) →
      4 ^ Module.finrank ℝ V - totalPotential W A B ≤ gap →
      totalWeight W A B ≤ 1 := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | ind gap ih =>
    intro ι _ _ A B hAB hA_hom hB_hom hgap
    classical
    by_cases hfull : ∀ i k,
        Module.finrank ℝ ↥(A i ⊓ W k) + Module.finrank ℝ ↥(B i ⊓ W k) = Module.finrank ℝ ↥(W k)
    · exact sum_pairWeight_le_one_of_full hW hAB hA_hom hB_hom hfull
    · push Not at hfull
      obtain ⟨i₀, k₀, hk₀⟩ := hfull
      have hle := finrank_inf_add_finrank_inf_le (hAB.disjoint i₀) (W k₀)
      have hlt : Module.finrank ℝ ↥(A i₀ ⊓ W k₀) + Module.finrank ℝ ↥(B i₀ ⊓ W k₀) <
          Module.finrank ℝ ↥(W k₀) := lt_of_le_of_ne hle hk₀
      have hsub_lt : (A i₀ ⊓ W k₀) ⊔ (B i₀ ⊓ W k₀) < W k₀ :=
        sup_inf_lt_of_finrank_add_lt (hAB.disjoint i₀) hlt
      obtain ⟨x, hxW, hx_not⟩ : ∃ x ∈ W k₀, x ∉ (A i₀ ⊓ W k₀) ⊔ (B i₀ ⊓ W k₀) := by
        by_contra! hsub
        exact hsub_lt.not_ge fun y hy ↦ hsub y hy
      let : DirectSum.Decomposition W := hW.chooseDecomposition
      have hA_hom' : ∀ i, DirectSum.SetLike.IsHomogeneous W (A i) :=
        fun i ↦ (Submodule.isHomogeneous_iff_iSup_inf_eq W (A i)).mpr (hA_hom i)
      have hB_hom' : ∀ i, DirectSum.SetLike.IsHomogeneous W (B i) :=
        fun i ↦ (Submodule.isHomogeneous_iff_iSup_inf_eq W (B i)).mpr (hB_hom i)
      let L := Submodule.span ℝ {x}
      have hAB_split := split_isSkewBollobasSystem hAB hA_hom' hB_hom' hxW hx_not
      obtain ⟨hA_split, hB_split⟩ := split_isHomogeneous hA_hom' hB_hom' hxW
      have hpot_orig : totalPotential W A B ≤ 4 ^ Module.finrank ℝ V :=
        totalPotential_le_four_pow hW hAB
      have hpot_split : totalPotential W (splitA A i₀ L) (splitB B i₀ L) ≤
          4 ^ Module.finrank ℝ V :=
        totalPotential_le_four_pow hW hAB_split
      have hpot_inc : totalPotential W A B + 3 ≤
          totalPotential W (splitA A i₀ L) (splitB B i₀ L) :=
        totalPotential_lt_split hA_hom' hB_hom' hxW hx_not
      have hgap_lt : 4 ^ Module.finrank ℝ V -
          totalPotential W (splitA A i₀ L) (splitB B i₀ L) < gap := by omega
      have hw := ih _ hgap_lt (PairSplitIdx i₀) (splitA A i₀ L) (splitB B i₀ L)
        hAB_split hA_split hB_split le_rfl
      rwa [totalWeight_split hA_hom' hB_hom' hxW hx_not] at hw

/-- **Direct-Sum Skew Bollobás Weight Inequality**: if `V` is a
finite-dimensional real vector space with internal direct-sum decomposition `W : κ → Submodule ℝ V`
and `(A, B)` is a homogeneous skew Bollobás system of subspaces, then
`∑ i : ι, (∏ k : κ, ((a_{i,k} + b_{i,k}).choose a_{i,k} * (1 + a_{i,k} + b_{i,k})))⁻¹ ≤ 1`,
where `a_{i,k} = finrank ℝ ↥(A i ⊓ W k)` and `b_{i,k} = finrank ℝ ↥(B i ⊓ W k)`. -/
theorem theorem_1_7 {V ι κ : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [LinearOrder ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {W : κ → Submodule ℝ V} (hW : DirectSum.IsInternal W)
    {A B : ι → Submodule ℝ V} (hAB : Submodule.IsSkewBollobasSystem A B)
    (hA_hom : ∀ i, (⨆ k, A i ⊓ W k) = A i) (hB_hom : ∀ i, (⨆ k, B i ⊓ W k) = B i) :
    ∑ i : ι, (∏ k : κ, (((Module.finrank ℝ ↥(A i ⊓ W k) + Module.finrank ℝ ↥(B i ⊓ W k)).choose
      (Module.finrank ℝ ↥(A i ⊓ W k)) : ℝ) * (1 + (Module.finrank ℝ ↥(A i ⊓ W k) : ℝ) +
      (Module.finrank ℝ ↥(B i ⊓ W k) : ℝ))))⁻¹ ≤ 1 := by
  classical
  let e₀ := (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
  let he : Fin (Fintype.card ι) ≃ ι :=
    { toFun := fun j ↦ (e₀ j).1
      invFun := fun i ↦ e₀.symm ⟨i, Finset.mem_univ i⟩
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ by simp }
  have he_mono : StrictMono he := fun _ _ hab ↦ e₀.strictMono hab
  let A' : Fin (Fintype.card ι) → Submodule ℝ V := A ∘ he
  let B' : Fin (Fintype.card ι) → Submodule ℝ V := B ∘ he
  have hsum :
      ∑ i : ι, (∏ k : κ, (((Module.finrank ℝ ↥(A i ⊓ W k) +
        Module.finrank ℝ ↥(B i ⊓ W k)).choose (Module.finrank ℝ ↥(A i ⊓ W k)) : ℝ) *
        (1 + (Module.finrank ℝ ↥(A i ⊓ W k) : ℝ) +
          (Module.finrank ℝ ↥(B i ⊓ W k) : ℝ))))⁻¹ =
        totalWeight W A' B' := by
    change totalWeight W A B = totalWeight W A' B'
    rw [totalWeight, totalWeight, ← Fintype.sum_equiv he (fun j ↦ pairWeight W (A' j) (B' j))
      (fun i ↦ pairWeight W (A i) (B i)) (fun _ ↦ rfl)]
  rw [hsum]
  exact directSum_skew_aux hW (4 ^ Module.finrank ℝ V - totalPotential W A' B')
    (Fin (Fintype.card ι)) A' B' (hAB.comp_strictMono he_mono)
    (fun j ↦ hA_hom (he j)) (fun j ↦ hB_hom (he j)) le_rfl

end DirectSumSkewPairs

section SetPartitionCorollaries

/-! ### Coordinate-subspace realization and set-partition corollaries -/

private noncomputable def coordSpan {U : Type*} [Fintype U] (S : Finset U) :
    Submodule ℝ (U → ℝ) :=
  Submodule.span ℝ (Pi.basisFun ℝ U '' (S : Set U))

private lemma mem_coordSpan_iff {U : Type*} [Fintype U] (S : Finset U) (v : U → ℝ) :
    v ∈ coordSpan S ↔ ∀ u : U, u ∉ S → v u = 0 := by
  classical
  constructor
  · intro hv
    refine Submodule.span_induction ?_ (fun _ _ ↦ rfl)
      (fun x y _ _ hx hy u hu ↦ by simp [hx u hu, hy u hu])
      (fun c x _ hx u hu ↦ by simp [hx u hu]) hv
    rintro _ ⟨s, hs, rfl⟩ u hu
    have hne : u ≠ s := fun h ↦ hu (h ▸ hs)
    simp [Pi.basisFun_apply, Pi.single_eq_of_ne hne]
  · intro hv
    have hsum : v = ∑ s ∈ S, v s • Pi.basisFun ℝ U s := by
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
      by_cases hu : u ∈ S
      · rw [Finset.sum_eq_single u (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
          (fun hnu ↦ False.elim (hnu hu))]
        simp
      · rw [hv u hu]
        symm
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne : u ≠ s := fun h ↦ hu (h ▸ hs)
        simp [Pi.single_eq_of_ne hne]
    rw [hsum]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨s, hs, rfl⟩

private lemma coordSpan_inf {U : Type*} [Fintype U] [DecidableEq U] (S T : Finset U) :
    coordSpan S ⊓ coordSpan T = coordSpan (S ∩ T) := by
  ext v
  simp only [Submodule.mem_inf, mem_coordSpan_iff, Finset.mem_inter]
  constructor
  · rintro ⟨hS, hT⟩ u hu
    by_cases huS : u ∈ S
    · exact hT u fun huT ↦ hu ⟨huS, huT⟩
    · exact hS u huS
  · intro hST
    exact ⟨fun u huS ↦ hST u fun h ↦ huS h.1, fun u huT ↦ hST u fun h ↦ huT h.2⟩

private lemma disjoint_coordSpan_iff {U : Type*} [Fintype U] (S T : Finset U) :
    Disjoint (coordSpan S) (coordSpan T) ↔ Disjoint S T := by
  classical
  constructor
  · intro hdisj
    rw [Finset.disjoint_left]
    intro u huS huT
    have hmem : Pi.basisFun ℝ U u ∈ coordSpan S ⊓ coordSpan T :=
      ⟨Submodule.subset_span ⟨u, huS, rfl⟩, Submodule.subset_span ⟨u, huT, rfl⟩⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    have h1 := congrFun hmem u
    simp [Pi.basisFun_apply] at h1
  · intro hdisj
    rw [disjoint_iff, coordSpan_inf, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
      Submodule.eq_bot_iff]
    intro v hv
    ext u
    exact (mem_coordSpan_iff ∅ v).mp hv u (Finset.notMem_empty u)

private lemma finrank_coordSpan {U : Type*} [Fintype U] (S : Finset U) :
    Module.finrank ℝ ↥(coordSpan S) = #S := by
  have himg : Pi.basisFun ℝ U '' (S : Set U) =
      Set.range (fun u : ↥S ↦ Pi.basisFun ℝ U u.1) := by
    ext v
    simp
  have hli : LinearIndependent ℝ (fun u : ↥S ↦ Pi.basisFun ℝ U u.1) :=
    (Pi.basisFun ℝ U).linearIndependent.comp Subtype.val Subtype.val_injective
  rw [coordSpan, himg, finrank_span_eq_card hli, Fintype.card_coe]

private lemma card_subtype_inter_subtype {α : Type*} [DecidableEq α] {U : Finset α}
    (S T : Finset α) (hT : T ⊆ U) :
    #(S.subtype (· ∈ U) ∩ T.subtype (· ∈ U)) = #(S ∩ T) := by
  let emb : ↥U ↪ α := Function.Embedding.subtype _
  have hmap : (S.subtype (· ∈ U) ∩ T.subtype (· ∈ U)).map emb = S ∩ T := by
    ext x
    simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_subtype,
      Function.Embedding.coe_subtype, emb]
    constructor
    · rintro ⟨⟨y, _⟩, ⟨hyS, hyT⟩, rfl⟩
      exact ⟨hyS, hyT⟩
    · rintro ⟨hxS, hxT⟩
      exact ⟨⟨x, hT hxT⟩, ⟨hxS, hxT⟩, rfl⟩
  rw [← hmap, Finset.card_map]

private lemma disjoint_subtype_iff {α : Type*} [DecidableEq α] {U S T : Finset α}
    (hS : S ⊆ U) (_hT : T ⊆ U) :
    Disjoint (S.subtype (· ∈ U)) (T.subtype (· ∈ U)) ↔ Disjoint S T := by
  simp only [Finset.disjoint_left, Finset.mem_subtype]
  constructor
  · intro h x hxS hxT
    exact h (a := ⟨x, hS hxS⟩) hxS hxT
  · intro h x hxS hxT
    exact h hxS hxT

/-- **Direct-Sum Set-Partition Skew Inequality**: if
`X : Fin r → Finset α` are pairwise disjoint blocks and `(A, B)` is an ordered skew Bollobás
system supported in `Finset.univ.biUnion X`, then
`∑ i : ι, (∏ k : Fin r, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) *`
`(1 + #(A i ∩ X k) + #(B i ∩ X k))))⁻¹ ≤ 1`. -/
theorem corollary_1_8 {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι] {r : ℕ}
    {X : Fin r → Finset α} (hX : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    {A B : ι → Finset α} (hAX : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (hBX : ∀ i, B i ⊆ Finset.univ.biUnion X) (hskew : Finset.IsOrderedSkewBollobas A B) :
    ∑ i : ι, (∏ k : Fin r, (((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ) *
      (1 + (#(A i ∩ X k) : ℝ) + (#(B i ∩ X k) : ℝ))))⁻¹ ≤ 1 := by
  let U : Finset α := Finset.univ.biUnion X
  let V := ↥U → ℝ
  let b := Pi.basisFun ℝ ↥U
  let W : Fin r → Submodule ℝ V := fun k ↦ coordSpan ((X k).subtype (· ∈ U))
  let A' : ι → Submodule ℝ V := fun i ↦ coordSpan ((A i).subtype (· ∈ U))
  let B' : ι → Submodule ℝ V := fun i ↦ coordSpan ((B i).subtype (· ∈ U))
  let blk : ↥U → Fin r := fun u ↦ (Finset.mem_biUnion.mp u.2).choose
  have hblk_mem : ∀ u : ↥U, u.1 ∈ X (blk u) :=
    fun u ↦ (Finset.mem_biUnion.mp u.2).choose_spec.2
  have hfiber : ∀ k : Fin r, {u : ↥U | blk u = k} = ((X k).subtype (· ∈ U) : Set ↥U) := by
    intro k
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_subtype]
    constructor
    · intro hk
      exact hk ▸ hblk_mem u
    · intro hxk
      by_contra hne
      exact Finset.disjoint_left.mp (hX hne) (hblk_mem u) hxk
  have hW : DirectSum.IsInternal W := by
    have h := Module.Basis.isInternal_span_image_fiber b blk
    simpa only [W, coordSpan, hfiber] using h
  have hskew' : Submodule.IsSkewBollobasSystem A' B' := by
    refine Submodule.isSkewBollobasSystem_iff.2 ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [disjoint_coordSpan_iff, disjoint_subtype_iff (hAX i) (hBX i)]
      exact hskew.disjoint i
    · rw [disjoint_coordSpan_iff, disjoint_subtype_iff (hAX i) (hBX j)]
      exact hskew.not_disjoint hij
  have hX_sub : ∀ k : Fin r, X k ⊆ U :=
    fun k x hx ↦ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩
  have hhom_sub : ∀ S : Finset ↥U, (⨆ k, coordSpan S ⊓ W k) = coordSpan S := by
    intro S
    refine le_antisymm (iSup_le fun _ ↦ inf_le_left) ?_
    rw [coordSpan, Submodule.span_le]
    rintro _ ⟨u, huS, rfl⟩
    refine Submodule.mem_iSup_of_mem (blk u) ⟨Submodule.subset_span ⟨u, huS, rfl⟩, ?_⟩
    exact Submodule.subset_span ⟨u, Finset.mem_subtype.mpr (hblk_mem u), rfl⟩
  have hA_hom : ∀ i, (⨆ k, A' i ⊓ W k) = A' i := fun i ↦ hhom_sub _
  have hB_hom : ∀ i, (⨆ k, B' i ⊓ W k) = B' i := fun i ↦ hhom_sub _
  have hdimA : ∀ i k, Module.finrank ℝ ↥(A' i ⊓ W k) = #(A i ∩ X k) := fun i k ↦ by
    dsimp only [A', W]
    rw [coordSpan_inf, finrank_coordSpan]
    exact card_subtype_inter_subtype (A i) (X k) (hX_sub k)
  have hdimB : ∀ i k, Module.finrank ℝ ↥(B' i ⊓ W k) = #(B i ∩ X k) := fun i k ↦ by
    dsimp only [B', W]
    rw [coordSpan_inf, finrank_coordSpan]
    exact card_subtype_inter_subtype (B i) (X k) (hX_sub k)
  simpa only [hdimA, hdimB] using theorem_1_7 hW hskew' hA_hom hB_hom

/-- **Yue's Partitioned Skew Bollobás Inequality**: for pairwise disjoint
blocks `X : Fin r → Finset α` and an ordered skew Bollobás system `(A, B)` supported in
`Finset.univ.biUnion X`,
`(∑ i : ι, (∏ k : Fin r, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ))⁻¹) ≤`
`∏ k : Fin r, (1 + (#(X k) : ℝ))` and
`∏ k : Fin r, (1 + (#(X k) : ℝ)) ≤ (1 + (#(Finset.univ.biUnion X) : ℝ) / (r : ℝ)) ^ r`. -/
theorem theorem_1_5 {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι] {r : ℕ}
    {X : Fin r → Finset α} (hX : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    {A B : ι → Finset α} (hAX : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (hBX : ∀ i, B i ⊆ Finset.univ.biUnion X) (hskew : Finset.IsOrderedSkewBollobas A B) :
    (∑ i : ι, (∏ k : Fin r, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ))⁻¹) ≤
      ∏ k : Fin r, (1 + (#(X k) : ℝ)) ∧
    ∏ k : Fin r, (1 + (#(X k) : ℝ)) ≤
      (1 + (#(Finset.univ.biUnion X) : ℝ) / (r : ℝ)) ^ r := by
  refine ⟨?_, ?_⟩
  · let P : ℝ := ∏ k : Fin r, (1 + (#(X k) : ℝ))
    have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ by positivity
    have hterm_le : ∀ i : ι,
        (∏ k : Fin r, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ))⁻¹ * P⁻¹ ≤
          (∏ k : Fin r, (((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ) *
            (1 + (#(A i ∩ X k) : ℝ) + (#(B i ∩ X k) : ℝ))))⁻¹ := by
      intro i
      rw [← mul_inv, ← Finset.prod_mul_distrib]
      refine inv_anti₀ ?_ ?_
      · refine Finset.prod_pos fun k _ ↦ mul_pos ?_ (by positivity)
        exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
      · refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ ?_
        have hdisj_ik : Disjoint (A i ∩ X k) (B i ∩ X k) :=
          (hskew.disjoint i).mono Finset.inter_subset_left Finset.inter_subset_left
        have hcard_le : #(A i ∩ X k) + #(B i ∩ X k) ≤ #(X k) := by
          rw [← Finset.card_union_of_disjoint hdisj_ik]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
            Finset.inter_subset_right)
        have hcard_r : (#(A i ∩ X k) : ℝ) + (#(B i ∩ X k) : ℝ) ≤ (#(X k) : ℝ) := by
          exact_mod_cast hcard_le
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        positivity
    have hsum_mul :
        (∑ i : ι, (∏ k : Fin r,
          ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ))⁻¹) * P⁻¹ ≤ 1 := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans (corollary_1_8 hX hAX hBX hskew)
    calc
      (∑ i : ι, (∏ k : Fin r, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ))⁻¹)
        = ((∑ i : ι, (∏ k : Fin r,
            ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ))⁻¹) * P⁻¹) * P := by
          rw [mul_assoc, inv_mul_cancel₀ hP_pos.ne', mul_one]
      _ ≤ 1 * P := mul_le_mul_of_nonneg_right hsum_mul hP_pos.le
      _ = P := one_mul P
  · by_cases hr : r = 0
    · subst hr
      simp
    · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      let w : Fin r → ℝ := fun _ ↦ (r : ℝ)⁻¹
      let z : Fin r → ℝ := fun k ↦ 1 + (#(X k) : ℝ)
      have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin r)), 0 ≤ w k := fun _ _ ↦ by positivity
      have hw_sum : ∑ k ∈ (Finset.univ : Finset (Fin r)), w k = 1 := by
        simp [w, mul_inv_cancel₀ hr_pos.ne']
      have hz_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin r)), 0 ≤ z k := fun _ _ ↦ by positivity
      have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nonneg hw_sum hz_nonneg
      have hcard_union : #(Finset.univ.biUnion X) = ∑ k : Fin r, #(X k) :=
        Finset.card_biUnion fun k₁ _ k₂ _ hk ↦ hX hk
      have harith : ∑ k : Fin r, w k * z k = 1 + (#(Finset.univ.biUnion X) : ℝ) / (r : ℝ) := by
        simp only [w, z, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add, hcard_union]
        push_cast
        rw [mul_inv_cancel₀ hr_pos.ne', div_eq_inv_mul]
      have hprod_eq : ∏ k : Fin r, z k = (∏ k : Fin r, z k ^ (r : ℝ)⁻¹) ^ r := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hzk : 0 ≤ z k := hz_nonneg k (Finset.mem_univ k)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hzk, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
      rw [show (∏ k : Fin r, (1 + (#(X k) : ℝ))) = ∏ k : Fin r, z k from rfl, hprod_eq]
      rw [harith] at hgm
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun k _ ↦
        Real.rpow_nonneg (hz_nonneg k (Finset.mem_univ k)) _) hgm r

end SetPartitionCorollaries

section Witness

/-! ### Non-vacuity witness on `Fin 4 → ℝ` split as `2 + 2` -/

private lemma disjoint_span_singleton_of_coord_ne {n : ℕ} {u v : Fin n → ℝ}
    (i : Fin n) (hu0 : u i = 0) (hv0 : v i ≠ 0) :
    Disjoint (Submodule.span ℝ {u}) (Submodule.span ℝ {v}) := by
  rw [Submodule.disjoint_span_singleton]
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hci : c * u i = v i := by simpa [smul_eq_mul] using congrFun hc i
  rw [hu0, mul_zero] at hci
  exact False.elim (hv0 hci.symm)

private lemma disjoint_span_singleton_of_coords {n : ℕ} {u v : Fin n → ℝ}
    (i : Fin n) (hu0 : u i ≠ 0) (hv0 : v i = 0) :
    Disjoint (Submodule.span ℝ {u}) (Submodule.span ℝ {v}) :=
  (disjoint_span_singleton_of_coord_ne i hv0 hu0).symm

private lemma sup_span_inf_left {W₀ W₁ : Submodule ℝ (Fin 4 → ℝ)} (hd : Disjoint W₀ W₁)
    {u v : Fin 4 → ℝ} (hu : u ∈ W₀) (hv : v ∈ W₁) :
    (Submodule.span ℝ {u} ⊔ Submodule.span ℝ {v}) ⊓ W₀ = Submodule.span ℝ {u} := by
  refine le_antisymm ?_ (le_inf le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hu))
  intro x ⟨hx_sup, hxW₀⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hyW₀ : y ∈ W₀ := (Submodule.span_singleton_le_iff_mem _ _).mpr hu hy
  have hzW₁ : z ∈ W₁ := (Submodule.span_singleton_le_iff_mem _ _).mpr hv hz
  have hzW₀ : z ∈ W₀ := by
    simpa only [add_sub_cancel_left] using W₀.sub_mem hxW₀ hyW₀
  have hz0 : z = 0 := (Submodule.mem_bot ℝ).mp (disjoint_iff.mp hd ▸ ⟨hzW₀, hzW₁⟩)
  simpa [hz0] using hy

private lemma sup_span_inf_right {W₀ W₁ : Submodule ℝ (Fin 4 → ℝ)} (hd : Disjoint W₀ W₁)
    {u v : Fin 4 → ℝ} (hu : u ∈ W₀) (hv : v ∈ W₁) :
    (Submodule.span ℝ {u} ⊔ Submodule.span ℝ {v}) ⊓ W₁ = Submodule.span ℝ {v} := by
  rw [sup_comm]
  exact sup_span_inf_left hd.symm hv hu

private lemma disjoint_sup_span_pair {W₀ W₁ : Submodule ℝ (Fin 4 → ℝ)} (hdW : Disjoint W₀ W₁)
    {u p v q : Fin 4 → ℝ} (hu : u ∈ W₀) (hp : p ∈ W₀) (hv : v ∈ W₁) (hq : q ∈ W₁)
    (hup : Disjoint (Submodule.span ℝ {u}) (Submodule.span ℝ {p}))
    (hvq : Disjoint (Submodule.span ℝ {v}) (Submodule.span ℝ {q})) :
    Disjoint (Submodule.span ℝ {u} ⊔ Submodule.span ℝ {v})
      (Submodule.span ℝ {p} ⊔ Submodule.span ℝ {q}) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x ⟨hxA, hxB⟩
  obtain ⟨xu, hxu, xv, hxv, rfl⟩ := Submodule.mem_sup.mp hxA
  obtain ⟨xp, hxp, xq, hxq, heq⟩ := Submodule.mem_sup.mp hxB
  have hdiffW₀ : xu - xp ∈ W₀ := W₀.sub_mem
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu hxu)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hp hxp)
  have hdiffW₁ : xq - xv ∈ W₁ := W₁.sub_mem
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hq hxq)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv hxv)
  have hdiff_eq : xu - xp = xq - xv :=
    sub_eq_sub_iff_add_eq_add.mpr (heq.symm.trans (add_comm xp xq))
  have h0 : xu - xp = 0 := (Submodule.mem_bot ℝ).mp
    (disjoint_iff.mp hdW ▸ ⟨hdiffW₀, hdiff_eq ▸ hdiffW₁⟩)
  have hxu_eq : xu = xp := sub_eq_zero.mp h0
  have hxv_eq : xv = xq := (sub_eq_zero.mp (hdiff_eq ▸ h0)).symm
  have hxu0 : xu = 0 := (Submodule.mem_bot ℝ).mp
    (disjoint_iff.mp hup ▸ ⟨hxu, hxu_eq ▸ hxp⟩)
  have hxv0 : xv = 0 := (Submodule.mem_bot ℝ).mp
    (disjoint_iff.mp hvq ▸ ⟨hxv, hxv_eq ▸ hxq⟩)
  simp [hxu0, hxv0]

private def witnessW₀ : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {x | x 2 = 0 ∧ x 3 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩

private def witnessW₁ : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {x | x 0 = 0 ∧ x 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩

private def witnessW : Fin 2 → Submodule ℝ (Fin 4 → ℝ)
  | 0 => witnessW₀
  | 1 => witnessW₁

private lemma isCompl_witnessW : IsCompl witnessW₀ witnessW₁ := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx0, hx1⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · ext j
    fin_cases j <;> simp [hx0.1, hx0.2, hx1.1, hx1.2]
  · let y₀ : Fin 4 → ℝ := ![x 0, x 1, 0, 0]
    let y₁ : Fin 4 → ℝ := ![0, 0, x 2, x 3]
    have hy₀ : y₀ ∈ witnessW₀ := ⟨rfl, rfl⟩
    have hy₁ : y₁ ∈ witnessW₁ := ⟨rfl, rfl⟩
    have hxy : x = y₀ + y₁ := by
      ext j
      fin_cases j <;> simp [y₀, y₁]
    rw [hxy]
    exact Submodule.add_mem_sup hy₀ hy₁

private lemma isInternal_witnessW : DirectSum.IsInternal witnessW :=
  (DirectSum.isInternal_submodule_iff_isCompl witnessW (by decide : (0 : Fin 2) ≠ 1)
    (by ext k; fin_cases k <;> simp)).mpr isCompl_witnessW

private lemma finrank_witnessW (k : Fin 2) : Module.finrank ℝ (witnessW k) = 2 := by
  let eW₀ : (Fin 2 → ℝ) ≃ₗ[ℝ] witnessW₀ :=
    { toFun := fun v ↦ ⟨![v 0, v 1, 0, 0], ⟨rfl, rfl⟩⟩
      invFun := fun x ↦ ![x.1 0, x.1 1]
      map_add' := fun u v ↦ Subtype.ext (by ext j; fin_cases j <;> simp)
      map_smul' := fun c v ↦ Subtype.ext (by ext j; fin_cases j <;> simp)
      left_inv := fun v ↦ by ext j; fin_cases j <;> simp
      right_inv := fun x ↦ Subtype.ext (by ext j; fin_cases j <;> simp [x.2.1, x.2.2]) }
  let eW₁ : (Fin 2 → ℝ) ≃ₗ[ℝ] witnessW₁ :=
    { toFun := fun v ↦ ⟨![0, 0, v 0, v 1], ⟨rfl, rfl⟩⟩
      invFun := fun x ↦ ![x.1 2, x.1 3]
      map_add' := fun u v ↦ Subtype.ext (by ext j; fin_cases j <;> simp)
      map_smul' := fun c v ↦ Subtype.ext (by ext j; fin_cases j <;> simp)
      left_inv := fun v ↦ by ext j; fin_cases j <;> simp
      right_inv := fun x ↦ Subtype.ext (by ext j; fin_cases j <;> simp [x.2.1, x.2.2]) }
  fin_cases k
  · change Module.finrank ℝ witnessW₀ = 2
    rw [← eW₀.finrank_eq, Module.finrank_fin_fun]
  · change Module.finrank ℝ witnessW₁ = 2
    rw [← eW₁.finrank_eq, Module.finrank_fin_fun]

private def witnessU : Fin 4 → (Fin 4 → ℝ)
  | 0 => Pi.single 0 1
  | 1 => Pi.single 0 1
  | 2 => Pi.single 0 1 + Pi.single 1 1
  | 3 => Pi.single 0 1 + Pi.single 1 1

private def witnessV : Fin 4 → (Fin 4 → ℝ)
  | 0 => Pi.single 2 1
  | 1 => Pi.single 2 1 + Pi.single 3 1
  | 2 => Pi.single 2 1
  | 3 => Pi.single 2 1 + Pi.single 3 1

private def witnessP : Fin 4 → (Fin 4 → ℝ)
  | 0 => Pi.single 1 1
  | 1 => Pi.single 1 1
  | 2 => Pi.single 0 1
  | 3 => Pi.single 0 1

private def witnessQ : Fin 4 → (Fin 4 → ℝ)
  | 0 => Pi.single 3 1
  | 1 => Pi.single 2 1
  | 2 => Pi.single 3 1
  | 3 => Pi.single 2 1

private def witnessA (i : Fin 4) : Submodule ℝ (Fin 4 → ℝ) :=
  Submodule.span ℝ {witnessU i} ⊔ Submodule.span ℝ {witnessV i}

private def witnessB (i : Fin 4) : Submodule ℝ (Fin 4 → ℝ) :=
  Submodule.span ℝ {witnessP i} ⊔ Submodule.span ℝ {witnessQ i}

private lemma witnessU_mem (i : Fin 4) : witnessU i ∈ witnessW₀ := by
  fin_cases i <;> exact ⟨by simp [witnessU], by simp [witnessU]⟩

private lemma witnessP_mem (i : Fin 4) : witnessP i ∈ witnessW₀ := by
  fin_cases i <;> exact ⟨by simp [witnessP], by simp [witnessP]⟩

private lemma witnessV_mem (i : Fin 4) : witnessV i ∈ witnessW₁ := by
  fin_cases i <;> exact ⟨by simp [witnessV], by simp [witnessV]⟩

private lemma witnessQ_mem (i : Fin 4) : witnessQ i ∈ witnessW₁ := by
  fin_cases i <;> exact ⟨by simp [witnessQ], by simp [witnessQ]⟩

private lemma witnessU_ne (i : Fin 4) : witnessU i ≠ 0 := fun h ↦ by
  fin_cases i <;> simpa [witnessU] using congrFun h 0

private lemma witnessV_ne (i : Fin 4) : witnessV i ≠ 0 := fun h ↦ by
  fin_cases i <;> simpa [witnessV] using congrFun h 2

private lemma witnessP_ne (i : Fin 4) : witnessP i ≠ 0 := fun h ↦ by
  fin_cases i <;> first | simpa [witnessP] using congrFun h 1 | simpa [witnessP] using congrFun h 0

private lemma witnessQ_ne (i : Fin 4) : witnessQ i ≠ 0 := fun h ↦ by
  fin_cases i <;> first | simpa [witnessQ] using congrFun h 3 | simpa [witnessQ] using congrFun h 2

private lemma witness_not_disjoint_lt {i j : Fin 4} (hij : i < j) :
    ¬ Disjoint (witnessA i) (witnessB j) := by
  have hmem : ∀ {x : Fin 4 → ℝ}, x ≠ 0 → x ∈ witnessA i → x ∈ witnessB j →
      ¬ Disjoint (witnessA i) (witnessB j) := fun hx0 hxA hxB hd ↦
    hx0 ((Submodule.mem_bot ℝ).mp (disjoint_iff.mp hd ▸ ⟨hxA, hxB⟩))
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i < j at hij
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j
  all_goals
    try exact False.elim (by omega)
  · exact hmem (witnessV_ne 0) (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  · exact hmem (witnessU_ne 0) (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · exact hmem (witnessU_ne 0) (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · exact hmem (witnessU_ne 1) (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · exact hmem (witnessU_ne 1) (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · exact hmem (witnessV_ne 2) (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))

/-- Concrete non-vacuity witness for `theorem_1_7` on `Fin 4 → ℝ` split as `W 0 ⊕ W 1` (`2 + 2`)
with `m = 4` strictly skew homogeneous pairs (`Disjoint (A 1) (B 0)` yet
`0 < ∑ i, weight i ≤ 1`). -/
theorem exists_directSum_skewBollobas_pairs_witness :
    ∃ (W : Fin 2 → Submodule ℝ (Fin 4 → ℝ))
      (A B : Fin 4 → Submodule ℝ (Fin 4 → ℝ)),
      DirectSum.IsInternal W ∧
        (∀ k, Module.finrank ℝ (W k) = 2) ∧
        Submodule.IsSkewBollobasSystem A B ∧
        (∃ i j : Fin 4, i < j ∧ Disjoint (A j) (B i)) ∧
        (∀ i, (⨆ k, A i ⊓ W k) = A i) ∧
        (∀ i, (⨆ k, B i ⊓ W k) = B i) ∧
        0 < ∑ i : Fin 4, (∏ k : Fin 2,
          (((Module.finrank ℝ ↥(A i ⊓ W k) + Module.finrank ℝ ↥(B i ⊓ W k)).choose
            (Module.finrank ℝ ↥(A i ⊓ W k)) : ℝ) *
            (1 + (Module.finrank ℝ ↥(A i ⊓ W k) : ℝ) +
              (Module.finrank ℝ ↥(B i ⊓ W k) : ℝ))))⁻¹ ∧
        ∑ i : Fin 4, (∏ k : Fin 2,
          (((Module.finrank ℝ ↥(A i ⊓ W k) + Module.finrank ℝ ↥(B i ⊓ W k)).choose
            (Module.finrank ℝ ↥(A i ⊓ W k)) : ℝ) *
            (1 + (Module.finrank ℝ ↥(A i ⊓ W k) : ℝ) +
              (Module.finrank ℝ ↥(B i ⊓ W k) : ℝ))))⁻¹ ≤ 1 := by
  have hA0 : ∀ i, witnessA i ⊓ witnessW 0 = Submodule.span ℝ {witnessU i} :=
    fun i ↦ sup_span_inf_left isCompl_witnessW.disjoint (witnessU_mem i) (witnessV_mem i)
  have hA1 : ∀ i, witnessA i ⊓ witnessW 1 = Submodule.span ℝ {witnessV i} :=
    fun i ↦ sup_span_inf_right isCompl_witnessW.disjoint (witnessU_mem i) (witnessV_mem i)
  have hB0 : ∀ i, witnessB i ⊓ witnessW 0 = Submodule.span ℝ {witnessP i} :=
    fun i ↦ sup_span_inf_left isCompl_witnessW.disjoint (witnessP_mem i) (witnessQ_mem i)
  have hB1 : ∀ i, witnessB i ⊓ witnessW 1 = Submodule.span ℝ {witnessQ i} :=
    fun i ↦ sup_span_inf_right isCompl_witnessW.disjoint (witnessP_mem i) (witnessQ_mem i)
  have hup_disj : ∀ i,
      Disjoint (Submodule.span ℝ {witnessU i}) (Submodule.span ℝ {witnessP i}) := by
    intro i
    fin_cases i
    · exact disjoint_span_singleton_of_coords 0 (by simp [witnessU]) (by simp [witnessP])
    · exact disjoint_span_singleton_of_coords 0 (by simp [witnessU]) (by simp [witnessP])
    · exact disjoint_span_singleton_of_coords 1 (by simp [witnessU]) (by simp [witnessP])
    · exact disjoint_span_singleton_of_coords 1 (by simp [witnessU]) (by simp [witnessP])
  have hvq_disj : ∀ i,
      Disjoint (Submodule.span ℝ {witnessV i}) (Submodule.span ℝ {witnessQ i}) := by
    intro i
    fin_cases i
    · exact disjoint_span_singleton_of_coords 2 (by simp [witnessV]) (by simp [witnessQ])
    · exact disjoint_span_singleton_of_coords 3 (by simp [witnessV]) (by simp [witnessQ])
    · exact disjoint_span_singleton_of_coords 2 (by simp [witnessV]) (by simp [witnessQ])
    · exact disjoint_span_singleton_of_coords 3 (by simp [witnessV]) (by simp [witnessQ])
  have hA1B0 : Disjoint (witnessA 1) (witnessB 0) :=
    disjoint_sup_span_pair isCompl_witnessW.disjoint
      (witnessU_mem 1) (witnessP_mem 0) (witnessV_mem 1) (witnessQ_mem 0)
      (disjoint_span_singleton_of_coords 0 (by simp [witnessU]) (by simp [witnessP]))
      (disjoint_span_singleton_of_coords 2 (by simp [witnessV]) (by simp [witnessQ]))
  have hiSup_fin_two : ∀ f : Fin 2 → Submodule ℝ (Fin 4 → ℝ), (⨆ k, f k) = f 0 ⊔ f 1 := fun f ↦
    le_antisymm (iSup_le fun k ↦ by fin_cases k <;> [exact le_sup_left; exact le_sup_right])
      (sup_le (le_iSup f 0) (le_iSup f 1))
  have hskew : Submodule.IsSkewBollobasSystem witnessA witnessB :=
    Submodule.isSkewBollobasSystem_iff.2 ⟨fun i ↦ disjoint_sup_span_pair isCompl_witnessW.disjoint
      (witnessU_mem i) (witnessP_mem i) (witnessV_mem i) (witnessQ_mem i)
      (hup_disj i) (hvq_disj i), fun _ _ hij ↦ witness_not_disjoint_lt hij⟩
  have hA_hom : ∀ i, (⨆ k, witnessA i ⊓ witnessW k) = witnessA i := fun i ↦ by
    rw [hiSup_fin_two, hA0 i, hA1 i]
    rfl
  have hB_hom : ∀ i, (⨆ k, witnessB i ⊓ witnessW k) = witnessB i := fun i ↦ by
    rw [hiSup_fin_two, hB0 i, hB1 i]
    rfl
  have hdimA : ∀ i k, Module.finrank ℝ ↥(witnessA i ⊓ witnessW k) = 1 := fun i k ↦ by
    rcases k with ⟨_ | _ | k, hk⟩
    · change Module.finrank ℝ ↥(witnessA i ⊓ witnessW 0) = 1
      rw [(LinearEquiv.ofEq _ _ (hA0 i)).finrank_eq, finrank_span_singleton (witnessU_ne i)]
    · change Module.finrank ℝ ↥(witnessA i ⊓ witnessW 1) = 1
      rw [(LinearEquiv.ofEq _ _ (hA1 i)).finrank_eq, finrank_span_singleton (witnessV_ne i)]
    · exact False.elim (by omega)
  have hdimB : ∀ i k, Module.finrank ℝ ↥(witnessB i ⊓ witnessW k) = 1 := fun i k ↦ by
    rcases k with ⟨_ | _ | k, hk⟩
    · change Module.finrank ℝ ↥(witnessB i ⊓ witnessW 0) = 1
      rw [(LinearEquiv.ofEq _ _ (hB0 i)).finrank_eq, finrank_span_singleton (witnessP_ne i)]
    · change Module.finrank ℝ ↥(witnessB i ⊓ witnessW 1) = 1
      rw [(LinearEquiv.ofEq _ _ (hB1 i)).finrank_eq, finrank_span_singleton (witnessQ_ne i)]
    · exact False.elim (by omega)
  have hpos :
      0 < ∑ i : Fin 4, (∏ k : Fin 2,
        (((Module.finrank ℝ ↥(witnessA i ⊓ witnessW k) +
            Module.finrank ℝ ↥(witnessB i ⊓ witnessW k)).choose
          (Module.finrank ℝ ↥(witnessA i ⊓ witnessW k)) : ℝ) *
          (1 + (Module.finrank ℝ ↥(witnessA i ⊓ witnessW k) : ℝ) +
            (Module.finrank ℝ ↥(witnessB i ⊓ witnessW k) : ℝ))))⁻¹ := by
    simp only [hdimA, hdimB]
    norm_num
  exact ⟨witnessW, witnessA, witnessB, isInternal_witnessW, finrank_witnessW, hskew,
    ⟨0, 1, by decide, hA1B0⟩, hA_hom, hB_hom, hpos,
    theorem_1_7 isInternal_witnessW hskew hA_hom hB_hom⟩

end Witness

end Papers.arxiv_2603_25007
