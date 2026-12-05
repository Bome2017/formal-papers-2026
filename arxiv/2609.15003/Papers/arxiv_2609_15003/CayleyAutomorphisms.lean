module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Chen, Jie Zou, "The Borel
   Distinguishing Number of Schreier Graphs", arXiv:2609.15003,
   https://arxiv.org/abs/2609.15003. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15003.ShiftSpace
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Automorphisms of $\mathrm{Cay}(\mathbb{Z}^d, S)$ Fixing the Identity

Classification of origin-fixing Cayley graph automorphisms of $\mathbb{Z}^d$ equipped with its
standard symmetric generating set $S = \{\pm e_1, \dots, \pm e_d\}$ inside
`Papers.«arxiv-2609.15003»` for `arXiv:2609.15003v1`.

## Main declarations

* `Papers.«arxiv-2609.15003».Zd`: multiplicative group model `Multiplicative (Fin d → ℤ)` of
  $\mathbb{Z}^d$.
* `Papers.«arxiv-2609.15003».stdBasis`, `Papers.«arxiv-2609.15003».stdGen`,
  `Papers.«arxiv-2609.15003».stdGenFinset`, `Papers.«arxiv-2609.15003».stdGenSet`: standard basis
  vectors and symmetric generating set of cardinality `2 * d` (`isSymmetricGeneratingSet_stdGenSet`,
  `stdGenFinset_card`, `one_notMem_stdGenSet`).
* `Papers.«arxiv-2609.15003».negAut`: inversion automorphism $x \mapsto x^{-1}$ in
  `CayleyAutOrigin (Zd d) (stdGenSet d)`, nontrivial for `1 ≤ d` (`negAut_ne_one`).
* `Papers.«arxiv-2609.15003».cayleyAutOrigin_zd_mul`,
  `Papers.«arxiv-2609.15003».cayleyAutOriginZdAddEquiv`: multiplicativity (additivity in
  coordinates) of every origin-fixing Cayley automorphism of `Zd d`.
* `Papers.«arxiv-2609.15003».cayleyAutOrigin_zd_char`: signed coordinate-permutation classification
  of `CayleyAutOrigin (Zd d) (stdGenSet d)`.

## Source correspondence

* Section 5 (`main.tex:330–348`) and Section 5, Corollary 5.4 (`main.tex:426`) of
  `arXiv:2609.15003v1`:
  * Standard symmetric generators $S = \{\pm e_1, \dots, \pm e_d\}$ of $\mathbb{Z}^d$
    (`main.tex:330`): `Zd`, `stdBasis`, `stdGen`, `stdGenFinset`, `stdGenSet`, `stdGenSet_symm`,
    `one_notMem_stdGenSet`, `closure_stdGenSet_eq_top`, `isSymmetricGeneratingSet_stdGenSet`,
    `stdGenFinset_card`.
  * Lemma 5.1 (`\label{Ae}`, `main.tex:331–348`): `cayleyAutOrigin_zd_mul`,
    `cayleyAutOriginZdAddEquiv`, `cayleyAutOrigin_zd_char`.
  * Nontrivial inversion automorphism $g \mapsto g^{-1} \in A_e(\mathbb{Z}^d)$ (`main.tex:426`):
    `negAut`, `negAut_ne_one`.
-/

@[expose] public section

open Filter Finset Function Set
open scoped Pointwise

namespace Papers.arxiv_2609_15003

section ZdClassification

/-- Multiplicative model of $\mathbb{Z}^d$ interoperable with group Schreier and Cayley APIs. -/
abbrev Zd (d : ℕ) : Type := Multiplicative (Fin d → ℤ)

/-- Standard unit basis vector $e_i \in \mathbb{Z}^d$. -/
def stdBasis (d : ℕ) (i : Fin d) : Fin d → ℤ := Pi.single i (1 : ℤ)

@[simp] lemma stdBasis_apply_self {d : ℕ} (i : Fin d) : stdBasis d i i = 1 :=
  Pi.single_eq_same i 1

@[simp] lemma stdBasis_apply_of_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) : stdBasis d i j = 0 :=
  Pi.single_eq_of_ne h 1

/-- Standard multiplicative generator $\iota(e_i) \in \mathrm{Zd}\ d$. -/
def stdGen (d : ℕ) (i : Fin d) : Zd d := Multiplicative.ofAdd (stdBasis d i)

/-- Finite standard symmetric generating set $S = \{\pm e_1, \dots, \pm e_d\}$ of $\mathbb{Z}^d$. -/
noncomputable def stdGenFinset (d : ℕ) : Finset (Zd d) :=
  (Finset.univ : Finset (Fin d × Bool)).image fun p ↦
    if p.2 then stdGen d p.1 else (stdGen d p.1)⁻¹

/-- Underlying set of standard symmetric generators of $\mathbb{Z}^d$. -/
noncomputable def stdGenSet (d : ℕ) : Set (Zd d) := (stdGenFinset d : Set (Zd d))

/-- Membership characterization for `stdGenSet d` in terms of signed coordinate basis vectors. -/
lemma mem_stdGenSet_iff {d : ℕ} {g : Zd d} :
    g ∈ stdGenSet d ↔ ∃ (i : Fin d) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Multiplicative.toAdd g = ε • stdBasis d i := by
  rw [stdGenSet, stdGenFinset, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, b⟩, _, rfl⟩
    cases b
    · refine ⟨i, -1, Or.inr rfl, ?_⟩
      simp [stdGen, toAdd_inv]
    · refine ⟨i, 1, Or.inl rfl, ?_⟩
      simp [stdGen]
  · rintro ⟨i, ε, rfl | rfl, h⟩
    · refine ⟨⟨i, true⟩, Finset.mem_univ _, ?_⟩
      apply Multiplicative.toAdd.injective
      simpa [stdGen, one_smul] using h.symm
    · refine ⟨⟨i, false⟩, Finset.mem_univ _, ?_⟩
      apply Multiplicative.toAdd.injective
      simpa [stdGen, neg_smul, one_smul] using h.symm

/-- The standard generating set `stdGenSet d` of `Zd d` is closed under inversion. -/
theorem stdGenSet_symm (d : ℕ) : (stdGenSet d)⁻¹ = stdGenSet d := by
  ext g
  rw [Set.mem_inv, mem_stdGenSet_iff, mem_stdGenSet_iff]
  refine ⟨fun ⟨i, ε, hε, h⟩ ↦ ⟨i, -ε, ?_, ?_⟩, fun ⟨i, ε, hε, h⟩ ↦ ⟨i, -ε, ?_, ?_⟩⟩
  · rcases hε with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rw [neg_smul, ← h, toAdd_inv, neg_neg]
  · rcases hε with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rw [neg_smul, toAdd_inv, h]

/-- The identity element `1 : Zd d` does not belong to `stdGenSet d`. -/
theorem one_notMem_stdGenSet (d : ℕ) : (1 : Zd d) ∉ stdGenSet d := by
  rw [mem_stdGenSet_iff]
  rintro ⟨i, ε, hε, h⟩
  have hi := congrFun h i
  simp only [toAdd_one, Pi.zero_apply, Pi.smul_apply, stdBasis, Pi.single_eq_same,
    smul_eq_mul, mul_one] at hi
  rcases hε with rfl | rfl <;> omega

/-- The subgroup generated by `stdGenSet d` is the entire group `Zd d`. -/
theorem closure_stdGenSet_eq_top (d : ℕ) : Subgroup.closure (stdGenSet d) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hsingle : ∀ (i : Fin d) (c : ℤ),
      Multiplicative.ofAdd (c • stdBasis d i) ∈ Subgroup.closure (stdGenSet d) := by
    intro i c
    have hg : stdGen d i ∈ Subgroup.closure (stdGenSet d) :=
      Subgroup.subset_closure (mem_stdGenSet_iff.mpr ⟨i, 1, Or.inl rfl, by simp [stdGen]⟩)
    have hpow := Subgroup.zpow_mem (Subgroup.closure (stdGenSet d)) hg c
    simpa [stdGen, ← ofAdd_zsmul] using hpow
  have hsum : Multiplicative.toAdd g = ∑ i : Fin d, Multiplicative.toAdd g i • stdBasis d i := by
    ext j
    simp [stdBasis, Finset.sum_apply, Pi.single_apply]
  have hprod : g = ∏ i : Fin d, Multiplicative.ofAdd (Multiplicative.toAdd g i • stdBasis d i) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    exact hsum
  rw [hprod]
  exact Subgroup.prod_mem _ fun i _ ↦ hsingle i (Multiplicative.toAdd g i)

/-- `stdGenSet d` is a symmetric generating set of `Zd d`. -/
theorem isSymmetricGeneratingSet_stdGenSet (d : ℕ) :
    Group.IsSymmetricGeneratingSet (stdGenSet d) :=
  ⟨stdGenSet_symm d, closure_stdGenSet_eq_top d⟩

/-- The finite standard generating set `stdGenFinset d` has cardinality `2 * d`. -/
theorem stdGenFinset_card (d : ℕ) : (stdGenFinset d).card = 2 * d := by
  have hinj : Function.Injective (fun p : Fin d × Bool ↦
      if p.2 then stdGen d p.1 else (stdGen d p.1)⁻¹) := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hadd := congrArg Multiplicative.toAdd h
    cases b₁ <;> cases b₂ <;> dsimp only at hadd
    · simp only [stdGen] at hadd
      have hi : i₁ = i₂ := by
        by_contra hne
        have h0 := congrFun hadd i₁
        simp [stdBasis, hne] at h0
      subst hi; rfl
    · simp only [stdGen] at hadd
      have hi : i₁ = i₂ := by
        by_contra hne
        have h0 := congrFun hadd i₁
        simp [stdBasis, hne] at h0
      subst hi
      have h0 := congrFun hadd i₁
      simp [stdBasis] at h0
    · simp only [stdGen] at hadd
      have hi : i₁ = i₂ := by
        by_contra hne
        have h0 := congrFun hadd i₁
        simp [stdBasis, hne] at h0
      subst hi
      have h0 := congrFun hadd i₁
      simp [stdBasis] at h0
    · simp only [stdGen] at hadd
      have hi : i₁ = i₂ := by
        by_contra hne
        have h0 := congrFun hadd i₁
        simp [stdBasis, hne] at h0
      subst hi; rfl
  rw [stdGenFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Inversion automorphism `x ↦ x⁻¹` (negation in additive coordinates) in
`CayleyAutOrigin (Zd d) (stdGenSet d)`. -/
noncomputable def negAut (d : ℕ) : CayleyAutOrigin (Zd d) (stdGenSet d) :=
  ⟨⟨{ toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv },
    by
      intro u v
      simp only [Equiv.coe_fn_mk, SimpleGraph.rightCayley_adj_of_symm (stdGenSet_symm d),
        ne_eq, inv_inj]
      refine and_congr_right fun _ ↦ ?_
      have heq : v⁻¹ * (u⁻¹)⁻¹ = (v * u⁻¹)⁻¹ := by
        rw [inv_inv, mul_comm v⁻¹ u, mul_inv_rev, inv_inv]
      rw [heq, ← Set.mem_inv, stdGenSet_symm]⟩,
   inv_one⟩

/-- For `1 ≤ d`, the inversion automorphism `negAut d` is distinct from `1`. -/
theorem negAut_ne_one {d : ℕ} (hd : 1 ≤ d) : negAut d ≠ 1 := by
  intro h
  have hg := congrArg (fun γ : CayleyAutOrigin (Zd d) (stdGenSet d) ↦
    Multiplicative.toAdd (γ.1 (stdGen d ⟨0, hd⟩)) ⟨0, hd⟩) h
  simp [negAut, stdGen, stdBasis] at hg

private lemma zd_adj_iff {d : ℕ} {u v : Fin d → ℤ} :
    (SimpleGraph.rightCayley (stdGenSet d)).Adj
        (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      ∃ (i : Fin d) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ v - u = ε • stdBasis d i := by
  rw [SimpleGraph.rightCayley_adj_of_symm (stdGenSet_symm d), mem_stdGenSet_iff]
  constructor
  · rintro ⟨_, i, ε, hε, h⟩
    refine ⟨i, ε, hε, ?_⟩
    simpa [toAdd_mul, toAdd_inv, sub_eq_add_neg] using h
  · rintro ⟨i, ε, hε, h⟩
    refine ⟨?_, i, ε, hε, ?_⟩
    · intro hEq
      have h0 : v - u = 0 := sub_eq_zero.mpr (Multiplicative.ofAdd.injective hEq).symm
      rw [h0] at h
      have hi := congrFun h.symm i
      simp only [Pi.zero_apply, Pi.smul_apply, stdBasis, Pi.single_eq_same, smul_eq_mul,
        mul_one] at hi
      rcases hε with rfl | rfl <;> omega
    · simpa [toAdd_mul, toAdd_inv, sub_eq_add_neg] using h

private lemma zd_commonNeighbor_opp {d : ℕ} (z : Fin d → ℤ) {i : Fin d} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {w : Fin d → ℤ} :
    ((SimpleGraph.rightCayley (stdGenSet d)).Adj
        (Multiplicative.ofAdd (z + ε • stdBasis d i)) (Multiplicative.ofAdd w) ∧
      (SimpleGraph.rightCayley (stdGenSet d)).Adj
        (Multiplicative.ofAdd (z - ε • stdBasis d i)) (Multiplicative.ofAdd w)) ↔
      w = z := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [zd_adj_iff] at h₁ h₂
    obtain ⟨j₁, δ₁, hδ₁, hw₁⟩ := h₁
    obtain ⟨j₂, δ₂, hδ₂, hw₂⟩ := h₂
    have hdiff : 2 • (ε • stdBasis d i) = δ₂ • stdBasis d j₂ - δ₁ • stdBasis d j₁ := by
      have : (w - (z - ε • stdBasis d i)) - (w - (z + ε • stdBasis d i)) =
          2 • (ε • stdBasis d i) := by abel
      rw [← this, hw₁, hw₂]
    have heval := congrFun hdiff i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at heval
    have hj₁ : j₁ = i ∧ δ₁ = -ε := by
      rcases eq_or_ne i j₁ with hji₁ | hji₁ <;> rcases eq_or_ne i j₂ with hji₂ | hji₂
      · rw [← hji₁, ← hji₂, stdBasis_apply_self] at heval
        rcases hε with rfl | rfl <;> rcases hδ₁ with rfl | rfl <;> rcases hδ₂ with rfl | rfl <;>
          first | exact ⟨hji₁.symm, rfl⟩ | omega
      · rw [stdBasis_apply_of_ne hji₂, ← hji₁, stdBasis_apply_self] at heval
        rcases hε with rfl | rfl <;> rcases hδ₁ with rfl | rfl <;> omega
      · rw [stdBasis_apply_of_ne hji₁, ← hji₂, stdBasis_apply_self] at heval
        rcases hε with rfl | rfl <;> rcases hδ₂ with rfl | rfl <;> omega
      · rw [stdBasis_apply_of_ne hji₁, stdBasis_apply_of_ne hji₂, stdBasis_apply_self] at heval
        rcases hε with rfl | rfl <;> omega
    have h0 : w - z = 0 := by
      calc w - z = (w - (z + ε • stdBasis d i)) + ε • stdBasis d i := by abel
        _ = δ₁ • stdBasis d j₁ + ε • stdBasis d i := by rw [hw₁]
        _ = (-ε) • stdBasis d i + ε • stdBasis d i := by rw [hj₁.1, hj₁.2]
        _ = 0 := by rw [neg_smul, neg_add_cancel]
    exact sub_eq_zero.mp h0
  · rintro rfl
    refine ⟨zd_adj_iff.mpr ⟨i, -ε, ?_, by rw [neg_smul]; abel⟩,
      zd_adj_iff.mpr ⟨i, ε, hε, by abel⟩⟩
    rcases hε with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma zd_commonNeighbor_nonopp {d : ℕ} (z : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j)
    {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ((SimpleGraph.rightCayley (stdGenSet d)).Adj
        (Multiplicative.ofAdd (z + ε₁ • stdBasis d i))
        (Multiplicative.ofAdd (z + ε₁ • stdBasis d i + ε₂ • stdBasis d j)) ∧
      (SimpleGraph.rightCayley (stdGenSet d)).Adj
        (Multiplicative.ofAdd (z + ε₂ • stdBasis d j))
        (Multiplicative.ofAdd (z + ε₁ • stdBasis d i + ε₂ • stdBasis d j))) ∧
      z + ε₁ • stdBasis d i + ε₂ • stdBasis d j ≠ z := by
  refine ⟨⟨zd_adj_iff.mpr ⟨j, ε₂, hε₂, by abel⟩, zd_adj_iff.mpr ⟨i, ε₁, hε₁, by abel⟩⟩, ?_⟩
  intro h
  have hi := congrArg (fun f ↦ f i) h
  simp only [Pi.add_apply, Pi.smul_apply, stdBasis_apply_self, stdBasis_apply_of_ne hij,
    smul_eq_mul, mul_one, mul_zero, add_zero] at hi
  rcases hε₁ with rfl | rfl <;> omega

private lemma zd_commonNeighbor_nonopp_mem {d : ℕ} (z : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j)
    {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {w : Fin d → ℤ}
    (h₁ : (SimpleGraph.rightCayley (stdGenSet d)).Adj
      (Multiplicative.ofAdd (z + ε₁ • stdBasis d i)) (Multiplicative.ofAdd w))
    (h₂ : (SimpleGraph.rightCayley (stdGenSet d)).Adj
      (Multiplicative.ofAdd (z + ε₂ • stdBasis d j)) (Multiplicative.ofAdd w)) :
    w = z ∨ w = z + ε₁ • stdBasis d i + ε₂ • stdBasis d j := by
  rw [zd_adj_iff] at h₁ h₂
  obtain ⟨k₁, δ₁, hδ₁, hw₁⟩ := h₁
  obtain ⟨k₂, δ₂, hδ₂, hw₂⟩ := h₂
  have hdiff : ε₁ • stdBasis d i - ε₂ • stdBasis d j =
      δ₂ • stdBasis d k₂ - δ₁ • stdBasis d k₁ := by
    have : (w - (z + ε₂ • stdBasis d j)) - (w - (z + ε₁ • stdBasis d i)) =
        ε₁ • stdBasis d i - ε₂ • stdBasis d j := by abel
    rw [← this, hw₁, hw₂]
  have hi := congrFun hdiff i
  have hj := congrFun hdiff j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply_self,
    stdBasis_apply_of_ne hij, stdBasis_apply_of_ne hij.symm, mul_one, mul_zero,
    sub_zero, zero_sub] at hi hj
  rcases eq_or_ne i k₁ with hki₁ | hki₁
  · rcases eq_or_ne i k₂ with hki₂ | hki₂
    · have hkj₁ : j ≠ k₁ := fun h ↦ hij (hki₁.trans h.symm)
      have hkj₂ : j ≠ k₂ := fun h ↦ hij (hki₂.trans h.symm)
      rw [stdBasis_apply_of_ne hkj₂, stdBasis_apply_of_ne hkj₁] at hj
      rcases hε₂ with rfl | rfl <;> omega
    · rcases eq_or_ne j k₂ with hkj₂ | hkj₂
      · rw [stdBasis_apply_of_ne hki₂, ← hki₁, stdBasis_apply_self] at hi
        have hδ₁' : δ₁ = -ε₁ := by omega
        left
        calc w = z + ε₁ • stdBasis d i + (w - (z + ε₁ • stdBasis d i)) := by abel
          _ = z + ε₁ • stdBasis d i + δ₁ • stdBasis d k₁ := by rw [hw₁]
          _ = z + ε₁ • stdBasis d i + (-ε₁) • stdBasis d i := by rw [← hki₁, hδ₁']
          _ = z := by rw [neg_smul]; abel
      · have hkj₁ : j ≠ k₁ := fun h ↦ hij (hki₁.trans h.symm)
        rw [stdBasis_apply_of_ne hkj₂, stdBasis_apply_of_ne hkj₁] at hj
        rcases hε₂ with rfl | rfl <;> omega
  · rcases eq_or_ne j k₁ with hkj₁ | hkj₁
    · rcases eq_or_ne i k₂ with hki₂ | hki₂
      · have hkj₂ : j ≠ k₂ := fun h ↦ hij (hki₂.trans h.symm)
        rw [stdBasis_apply_of_ne hkj₂, ← hkj₁, stdBasis_apply_self] at hj
        have hδ₁' : δ₁ = ε₂ := by omega
        right
        calc w = z + ε₁ • stdBasis d i + (w - (z + ε₁ • stdBasis d i)) := by abel
          _ = z + ε₁ • stdBasis d i + δ₁ • stdBasis d k₁ := by rw [hw₁]
          _ = z + ε₁ • stdBasis d i + ε₂ • stdBasis d j := by rw [← hkj₁, hδ₁']
      · rcases eq_or_ne j k₂ with hkj₂ | hkj₂
        · rw [stdBasis_apply_of_ne hki₂, stdBasis_apply_of_ne hki₁] at hi
          rcases hε₁ with rfl | rfl <;> omega
        · rw [stdBasis_apply_of_ne hki₂, stdBasis_apply_of_ne hki₁] at hi
          rcases hε₁ with rfl | rfl <;> omega
    · rcases eq_or_ne i k₂ with hki₂ | hki₂
      · have hkj₂ : j ≠ k₂ := fun h ↦ hij (hki₂.trans h.symm)
        rw [stdBasis_apply_of_ne hkj₂, stdBasis_apply_of_ne hkj₁] at hj
        rcases hε₂ with rfl | rfl <;> omega
      · rw [stdBasis_apply_of_ne hki₂, stdBasis_apply_of_ne hki₁] at hi
        rcases hε₁ with rfl | rfl <;> omega

private lemma adj_of_map_add {d : ℕ} (γ : SimpleGraph.rightCayley (stdGenSet d) ≃g
    SimpleGraph.rightCayley (stdGenSet d)) {u v : Fin d → ℤ}
    (h : (SimpleGraph.rightCayley (stdGenSet d)).Adj
      (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)) :
    (SimpleGraph.rightCayley (stdGenSet d)).Adj
      (Multiplicative.ofAdd (Multiplicative.toAdd (γ (Multiplicative.ofAdd u))))
      (Multiplicative.ofAdd (Multiplicative.toAdd (γ (Multiplicative.ofAdd v)))) := by
  simpa using γ.map_adj_iff.mpr h

private lemma cayleyAut_step_shift {d : ℕ} (γ : SimpleGraph.rightCayley (stdGenSet d) ≃g
    SimpleGraph.rightCayley (stdGenSet d)) (z : Fin d → ℤ)
    {i j : Fin d} {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    Multiplicative.toAdd (γ (Multiplicative.ofAdd (z + ε₂ • stdBasis d j + ε₁ • stdBasis d i))) -
      Multiplicative.toAdd (γ (Multiplicative.ofAdd (z + ε₂ • stdBasis d j))) =
      Multiplicative.toAdd (γ (Multiplicative.ofAdd (z + ε₁ • stdBasis d i))) -
        Multiplicative.toAdd (γ (Multiplicative.ofAdd z)) := by
  let g : (Fin d → ℤ) → (Fin d → ℤ) := fun u ↦ Multiplicative.toAdd (γ (Multiplicative.ofAdd u))
  change g (z + ε₂ • stdBasis d j + ε₁ • stdBasis d i) - g (z + ε₂ • stdBasis d j) =
    g (z + ε₁ • stdBasis d i) - g z
  have hadj_a : (SimpleGraph.rightCayley (stdGenSet d)).Adj
      (Multiplicative.ofAdd z) (Multiplicative.ofAdd (z + ε₁ • stdBasis d i)) :=
    zd_adj_iff.mpr ⟨i, ε₁, hε₁, by abel⟩
  obtain ⟨k₁, δ₁, hδ₁, hk₁⟩ := zd_adj_iff.mp (adj_of_map_add γ hadj_a)
  have hga : g (z + ε₁ • stdBasis d i) = g z + δ₁ • stdBasis d k₁ := by
    rw [← hk₁]; dsimp only [g]; abel
  by_cases hij : i = j
  · subst hij
    by_cases hsign : ε₁ = ε₂
    · subst hsign
      let z' := z + ε₁ • stdBasis d i
      have hopp := (zd_commonNeighbor_opp z' hε₁ (i := i) (w := z')).mpr rfl
      have hz'_sub : z' - ε₁ • stdBasis d i = z := by simp [z']
      have himg1 := adj_of_map_add γ hopp.1
      have himg2 : (SimpleGraph.rightCayley (stdGenSet d)).Adj
          (Multiplicative.ofAdd (g z)) (Multiplicative.ofAdd (g z')) :=
        adj_of_map_add γ (hz'_sub ▸ hopp.2)
      obtain ⟨k', δ', hδ', hk'⟩ := zd_adj_iff.mp (adj_of_map_add γ hopp.1.symm)
      have hgz' : g z' = g z + δ₁ • stdBasis d k₁ := hga
      have hgz'' : g (z' + ε₁ • stdBasis d i) = g z' + δ' • stdBasis d k' := by
        rw [← hk']; dsimp only [g]; abel
      have huniq : ∀ w : Fin d → ℤ,
          ((SimpleGraph.rightCayley (stdGenSet d)).Adj
              (Multiplicative.ofAdd (g (z' + ε₁ • stdBasis d i))) (Multiplicative.ofAdd w) ∧
            (SimpleGraph.rightCayley (stdGenSet d)).Adj
              (Multiplicative.ofAdd (g z)) (Multiplicative.ofAdd w)) →
          w = g z' := by
        intro w hw
        have hw1 : (SimpleGraph.rightCayley (stdGenSet d)).Adj
            (Multiplicative.ofAdd (z' + ε₁ • stdBasis d i))
            (Multiplicative.ofAdd (Multiplicative.toAdd (γ.symm (Multiplicative.ofAdd w)))) := by
          simpa [g] using γ.symm.map_adj_iff.mpr hw.1
        have hw2 : (SimpleGraph.rightCayley (stdGenSet d)).Adj
            (Multiplicative.ofAdd (z' - ε₁ • stdBasis d i))
            (Multiplicative.ofAdd (Multiplicative.toAdd (γ.symm (Multiplicative.ofAdd w)))) := by
          rw [hz'_sub]
          simpa [g] using γ.symm.map_adj_iff.mpr hw.2
        have heq := (zd_commonNeighbor_opp z' hε₁
          (w := Multiplicative.toAdd (γ.symm (Multiplicative.ofAdd w)))).mp ⟨hw1, hw2⟩
        have hret := congrArg (fun u ↦ Multiplicative.toAdd (γ (Multiplicative.ofAdd u))) heq
        simpa [g] using hret
      have hopp_eq : δ' • stdBasis d k' = δ₁ • stdBasis d k₁ := by
        by_contra hne
        by_cases hneg : δ' • stdBasis d k' = -(δ₁ • stdBasis d k₁)
        · have h2 : g (z' + ε₁ • stdBasis d i) = g z := by
            rw [hgz'', hneg, hgz']; abel
          have hinj : z' + ε₁ • stdBasis d i = z :=
            Multiplicative.ofAdd.injective (γ.injective (Multiplicative.toAdd.injective h2))
          have hcontra : (2 * ε₁) • stdBasis d i = 0 := by
            have : (z' + ε₁ • stdBasis d i) - z = (2 * ε₁) • stdBasis d i := by
              simp only [z']; module
            rw [hinj, sub_self] at this; exact this.symm
          have hi := congrFun hcontra i
          simp [stdBasis] at hi
          rcases hε₁ with rfl | rfl <;> omega
        · by_cases hkne : k' = k₁
          · subst hkne
            rcases hδ₁ with rfl | rfl <;> rcases hδ' with rfl | rfl <;>
              first | exact hne rfl | exact hneg (by simp [neg_smul])
          · have hnd1 : -δ₁ = 1 ∨ -δ₁ = -1 := by
              rcases hδ₁ with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
            have h2 := zd_commonNeighbor_nonopp (g z') hkne hδ' hnd1
            have hw2 : g z' + δ' • stdBasis d k' + (-δ₁) • stdBasis d k₁ = g z' := huniq _ ⟨by
              rw [hgz'']
              exact h2.1.1,
              by
              have heq : g z' + δ' • stdBasis d k' + (-δ₁) • stdBasis d k₁ =
                  g z + δ' • stdBasis d k' := by
                rw [hgz', neg_smul]; abel
              rw [heq]
              exact zd_adj_iff.mpr ⟨k', δ', hδ', by abel⟩⟩
            exact h2.2 hw2
      have hstep : g (z' + ε₁ • stdBasis d i) - g z' = g z' - g z := by
        rw [hgz'', hgz', hopp_eq]; abel
      simpa [z', add_assoc] using hstep
    · have hopp_sign : ε₂ = -ε₁ := by
        rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp_all
      subst hopp_sign
      have hcancel : z + (-ε₁) • stdBasis d i + ε₁ • stdBasis d i = z := by
        rw [neg_smul]; abel
      rw [hcancel]
      have hopp := (zd_commonNeighbor_opp z hε₁ (i := i) (w := z)).mpr rfl
      have hopp2 : (SimpleGraph.rightCayley (stdGenSet d)).Adj
          (Multiplicative.ofAdd z) (Multiplicative.ofAdd (z + (-ε₁) • stdBasis d i)) := by
        simpa [neg_smul, sub_eq_add_neg] using hopp.2.symm
      obtain ⟨k₂, δ₂, hδ₂, hk₂⟩ := zd_adj_iff.mp (adj_of_map_add γ hopp2)
      have hgb : g (z + (-ε₁) • stdBasis d i) = g z + δ₂ • stdBasis d k₂ := by
        rw [← hk₂]; dsimp only [g]; abel
      have huniq : ∀ w : Fin d → ℤ,
          ((SimpleGraph.rightCayley (stdGenSet d)).Adj
              (Multiplicative.ofAdd (g (z + ε₁ • stdBasis d i))) (Multiplicative.ofAdd w) ∧
            (SimpleGraph.rightCayley (stdGenSet d)).Adj
              (Multiplicative.ofAdd (g (z + (-ε₁) • stdBasis d i))) (Multiplicative.ofAdd w)) →
          w = g z := by
        intro w hw
        have hw1 : (SimpleGraph.rightCayley (stdGenSet d)).Adj
            (Multiplicative.ofAdd (z + ε₁ • stdBasis d i))
            (Multiplicative.ofAdd (Multiplicative.toAdd (γ.symm (Multiplicative.ofAdd w)))) := by
          simpa [g] using γ.symm.map_adj_iff.mpr hw.1
        have hw2 : (SimpleGraph.rightCayley (stdGenSet d)).Adj
            (Multiplicative.ofAdd (z - ε₁ • stdBasis d i))
            (Multiplicative.ofAdd (Multiplicative.toAdd (γ.symm (Multiplicative.ofAdd w)))) := by
          rw [sub_eq_add_neg, ← neg_smul]
          simpa [g] using γ.symm.map_adj_iff.mpr hw.2
        have heq := (zd_commonNeighbor_opp z hε₁
          (w := Multiplicative.toAdd (γ.symm (Multiplicative.ofAdd w)))).mp ⟨hw1, hw2⟩
        have hret := congrArg (fun u ↦ Multiplicative.toAdd (γ (Multiplicative.ofAdd u))) heq
        simpa [g] using hret
      have hopp_eq : δ₂ • stdBasis d k₂ = -(δ₁ • stdBasis d k₁) := by
        by_contra hne
        by_cases hk : k₁ = k₂
        · subst hk
          have hδ_eq : δ₂ = δ₁ := by
            rcases hδ₁ with rfl | rfl <;> rcases hδ₂ with rfl | rfl <;>
              first | rfl | exact False.elim (hne (by simp))
          have h2 : g (z + ε₁ • stdBasis d i) = g (z + (-ε₁) • stdBasis d i) := by
            rw [hga, hgb, hδ_eq]
          have hinj := Multiplicative.ofAdd.injective
            (γ.injective (Multiplicative.toAdd.injective h2))
          have h0 : (2 * ε₁) • stdBasis d i = 0 := by
            have : (z + ε₁ • stdBasis d i) - (z + (-ε₁) • stdBasis d i) =
                (2 * ε₁) • stdBasis d i := by module
            rw [hinj, sub_self] at this; exact this.symm
          have hi := congrFun h0 i
          simp [stdBasis_apply_self] at hi
          rcases hε₁ with rfl | rfl <;> omega
        · have h2 := zd_commonNeighbor_nonopp (g z) hk hδ₁ hδ₂
          have hw := huniq (g z + δ₁ • stdBasis d k₁ + δ₂ • stdBasis d k₂)
            ⟨by rw [hga]; exact h2.1.1, by rw [hgb]; exact h2.1.2⟩
          exact h2.2 hw
      rw [hga, hgb, hopp_eq]; abel
  · have hadj_b : (SimpleGraph.rightCayley (stdGenSet d)).Adj
        (Multiplicative.ofAdd z) (Multiplicative.ofAdd (z + ε₂ • stdBasis d j)) :=
      zd_adj_iff.mpr ⟨j, ε₂, hε₂, by abel⟩
    obtain ⟨k₂, δ₂, hδ₂, hk₂⟩ := zd_adj_iff.mp (adj_of_map_add γ hadj_b)
    have hgb : g (z + ε₂ • stdBasis d j) = g z + δ₂ • stdBasis d k₂ := by
      rw [← hk₂]; dsimp only [g]; abel
    have h2 := zd_commonNeighbor_nonopp z hij hε₁ hε₂
    have hadd_comm : z + ε₂ • stdBasis d j + ε₁ • stdBasis d i =
        z + ε₁ • stdBasis d i + ε₂ • stdBasis d j := by abel
    have himg1 : (SimpleGraph.rightCayley (stdGenSet d)).Adj
        (Multiplicative.ofAdd (g z + δ₁ • stdBasis d k₁))
        (Multiplicative.ofAdd (g (z + ε₂ • stdBasis d j + ε₁ • stdBasis d i))) := by
      rw [← hga, hadd_comm]
      exact adj_of_map_add γ h2.1.1
    have himg2 : (SimpleGraph.rightCayley (stdGenSet d)).Adj
        (Multiplicative.ofAdd (g z + δ₂ • stdBasis d k₂))
        (Multiplicative.ofAdd (g (z + ε₂ • stdBasis d j + ε₁ • stdBasis d i))) := by
      rw [← hgb, hadd_comm]
      exact adj_of_map_add γ h2.1.2
    have hkne : k₁ ≠ k₂ := by
      intro hkeq
      subst hkeq
      have hneg : δ₂ = -δ₁ := by
        rcases hδ₁ with rfl | rfl <;> rcases hδ₂ with rfl | rfl <;>
          first
          | rfl
          | (exfalso
             have hinj := Multiplicative.ofAdd.injective (γ.injective
               (Multiplicative.toAdd.injective (hga.trans hgb.symm)))
             have hi := congrFun hinj i
             simp [stdBasis, hij] at hi
             rcases hε₁ with rfl | rfl <;> omega)
      subst hneg
      have hmem := (zd_commonNeighbor_opp (g z) hδ₁
        (w := g (z + ε₂ • stdBasis d j + ε₁ • stdBasis d i))).mp
        ⟨himg1, by simpa [neg_smul, sub_eq_add_neg] using himg2⟩
      have hinj := Multiplicative.ofAdd.injective
        (γ.injective (Multiplicative.toAdd.injective hmem))
      exact h2.2 (hadd_comm ▸ hinj)
    rcases zd_commonNeighbor_nonopp_mem (g z) hkne hδ₁ hδ₂ himg1 himg2 with hEqz | hEqsum
    · have hinj := Multiplicative.ofAdd.injective
        (γ.injective (Multiplicative.toAdd.injective hEqz))
      exact absurd (hadd_comm ▸ hinj) h2.2
    · rw [hEqsum, hga, hgb]; abel

/-- Every origin-fixing Cayley automorphism of `Zd d` with respect to `stdGenSet d` is
multiplicative. -/
theorem cayleyAutOrigin_zd_mul {d : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d))
    (x y : Zd d) : γ.1 (x * y) = γ.1 x * γ.1 y := by
  let g : (Fin d → ℤ) → (Fin d → ℤ) := fun u ↦ Multiplicative.toAdd (γ.1 (Multiplicative.ofAdd u))
  have hg0 : g 0 = 0 := by
    simp [g]
  have hsubmonoid : Submonoid.closure (stdGenSet d) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have ha : a ∈ (Subgroup.closure (stdGenSet d)).toSubmonoid := by
      rw [closure_stdGenSet_eq_top]; trivial
    rwa [Subgroup.closure_toSubmonoid, stdGenSet_symm, Set.union_self] at ha
  have hstep_gen : ∀ (w : Zd d), w ∈ Submonoid.closure (stdGenSet d) →
      ∀ (z : Fin d → ℤ) (i : Fin d) (ε : ℤ), (ε = 1 ∨ ε = -1) →
        g (z + Multiplicative.toAdd w + ε • stdBasis d i) - g (z + Multiplicative.toAdd w) =
          g (z + ε • stdBasis d i) - g z := by
    intro w hw
    induction hw using Submonoid.closure_induction with
    | mem s hs =>
      intro z i ε hε
      obtain ⟨j, δ, hδ, hs_eq⟩ := mem_stdGenSet_iff.mp hs
      rw [hs_eq]
      exact cayleyAut_step_shift γ.1 z hε hδ
    | one =>
      intro z i ε _
      simp
    | mul w₁ w₂ _ _ ih₁ ih₂ =>
      intro z i ε hε
      have h2 := ih₂ (z + Multiplicative.toAdd w₁) i ε hε
      have h1 := ih₁ z i ε hε
      simpa [toAdd_mul, add_assoc] using h2.trans h1
  have hadd_gen : ∀ (z : Fin d → ℤ) (i : Fin d) (ε : ℤ), (ε = 1 ∨ ε = -1) →
      g (z + ε • stdBasis d i) = g z + g (ε • stdBasis d i) := by
    intro z i ε hε
    have h := hstep_gen (Multiplicative.ofAdd z) (by rw [hsubmonoid]; trivial) 0 i ε hε
    rw [toAdd_ofAdd, zero_add, zero_add, hg0, sub_zero] at h
    exact sub_eq_iff_eq_add'.mp h
  have hadd_all : ∀ (v : Zd d), v ∈ Submonoid.closure (stdGenSet d) →
      ∀ u : Fin d → ℤ, g (u + Multiplicative.toAdd v) = g u + g (Multiplicative.toAdd v) := by
    intro v hv
    induction hv using Submonoid.closure_induction with
    | mem s hs =>
      intro u
      obtain ⟨i, ε, hε, hs_eq⟩ := mem_stdGenSet_iff.mp hs
      rw [hs_eq]
      exact hadd_gen u i ε hε
    | one =>
      intro u
      simp [hg0]
    | mul v₁ v₂ _ _ ih₁ ih₂ =>
      intro u
      calc g (u + Multiplicative.toAdd (v₁ * v₂))
          = g (u + Multiplicative.toAdd v₁ + Multiplicative.toAdd v₂) := by
            rw [toAdd_mul, add_assoc]
        _ = g (u + Multiplicative.toAdd v₁) + g (Multiplicative.toAdd v₂) :=
            ih₂ (u + Multiplicative.toAdd v₁)
        _ = g u + g (Multiplicative.toAdd v₁) + g (Multiplicative.toAdd v₂) := by rw [ih₁ u]
        _ = g u + g (Multiplicative.toAdd v₁ + Multiplicative.toAdd v₂) := by
            rw [add_assoc, ih₂ (Multiplicative.toAdd v₁)]
        _ = g u + g (Multiplicative.toAdd (v₁ * v₂)) := by rw [toAdd_mul]
  have hxy := hadd_all y (by rw [hsubmonoid]; trivial) (Multiplicative.toAdd x)
  apply Multiplicative.toAdd.injective
  simpa [g, toAdd_mul] using hxy

/-- Additive equivalence repackaging of `cayleyAutOrigin_zd_mul` in coordinate form `Fin d → ℤ`. -/
noncomputable def cayleyAutOriginZdAddEquiv {d : ℕ}
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) :
    (Fin d → ℤ) ≃+ (Fin d → ℤ) where
  toFun u := Multiplicative.toAdd (γ.1 (Multiplicative.ofAdd u))
  invFun u := Multiplicative.toAdd (γ.1.symm (Multiplicative.ofAdd u))
  left_inv u := by simp
  right_inv u := by simp
  map_add' u v := by
    have hmul := cayleyAutOrigin_zd_mul γ (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)
    simpa [← ofAdd_add, toAdd_mul] using congrArg Multiplicative.toAdd hmul

/-- Every origin-fixing Cayley automorphism of `Zd d` with respect to `stdGenSet d` acts on
additive coordinates by a permutation `σ : Equiv.Perm (Fin d)` and signs `ε : Fin d → ℤ` in
`{1, -1}`: `toAdd (γ.1 (ofAdd x)) = ∑ i, (ε i * x i) • stdBasis d (σ i)`. -/
theorem cayleyAutOrigin_zd_char {d : ℕ} (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) :
    ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ x : Fin d → ℤ,
        Multiplicative.toAdd (γ.1 (Multiplicative.ofAdd x)) =
          ∑ i : Fin d, (ε i * x i) • stdBasis d (σ i) := by
  have himg : ∀ i : Fin d, ∃ (j : Fin d) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Multiplicative.toAdd (γ.1 (stdGen d i)) = ε • stdBasis d j := by
    intro i
    have hadj : (SimpleGraph.rightCayley (stdGenSet d)).Adj 1 (stdGen d i) :=
      (SimpleGraph.rightCayley_adj_of_symm (stdGenSet_symm d)).mpr ⟨by
        intro h
        have h0 := congrArg (fun z : Zd d ↦ Multiplicative.toAdd z i) h
        simp [stdGen, stdBasis] at h0,
        by
          rw [inv_one, mul_one]
          exact mem_stdGenSet_iff.mpr ⟨i, 1, Or.inl rfl, by simp [stdGen]⟩⟩
    have hadj' := γ.1.map_adj_iff.mpr hadj
    rw [γ.2, SimpleGraph.rightCayley_adj_of_symm (stdGenSet_symm d), inv_one, mul_one] at hadj'
    exact mem_stdGenSet_iff.mp hadj'.2
  choose σ₀ ε hε hσ₀ using himg
  have hinj : Function.Injective σ₀ := by
    intro i₁ i₂ hσeq
    have heq_or : Multiplicative.toAdd (γ.1 (stdGen d i₁)) =
        Multiplicative.toAdd (γ.1 (stdGen d i₂)) ∨
        Multiplicative.toAdd (γ.1 (stdGen d i₁)) =
          -(Multiplicative.toAdd (γ.1 (stdGen d i₂))) := by
      rw [hσ₀ i₁, hσ₀ i₂, hσeq]
      rcases hε i₁ with h1 | h1 <;> rcases hε i₂ with h2 | h2 <;>
        simp [h1, h2, neg_smul]
    rcases heq_or with h | h
    · have h1 := Multiplicative.ofAdd.injective (γ.1.injective (Multiplicative.toAdd.injective h))
      by_contra hne
      have hi := congrFun h1 i₁
      simp [stdBasis, hne] at hi
    · have hneg : γ.1 (stdGen d i₁) = γ.1 ((stdGen d i₂)⁻¹) := by
        apply Multiplicative.toAdd.injective
        have hmap := map_neg (cayleyAutOriginZdAddEquiv γ) (stdBasis d i₂)
        change Multiplicative.toAdd (γ.1 (stdGen d i₁)) =
          Multiplicative.toAdd (γ.1 ((stdGen d i₂)⁻¹))
        have h2 : Multiplicative.ofAdd (-stdBasis d i₂) = (stdGen d i₂)⁻¹ := by
          apply Multiplicative.toAdd.injective; simp [stdGen]
        rw [← h2]
        exact h.trans hmap.symm
      have h1 : stdBasis d i₁ = -stdBasis d i₂ :=
        Multiplicative.ofAdd.injective (γ.1.injective hneg)
      have hi := congrFun h1 i₁
      by_cases hne : i₁ = i₂
      · exact hne
      · simp [stdBasis, hne] at hi
  let σ : Equiv.Perm (Fin d) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, ε, hε, fun x ↦ ?_⟩
  let φ := cayleyAutOriginZdAddEquiv γ
  have hx : x = ∑ i : Fin d, x i • stdBasis d i := by
    ext j
    simp [stdBasis, Finset.sum_apply, Pi.single_apply]
  calc φ x = φ (∑ i : Fin d, x i • stdBasis d i) := congrArg φ hx
    _ = ∑ i : Fin d, φ (x i • stdBasis d i) := map_sum φ _ _
    _ = ∑ i : Fin d, x i • φ (stdBasis d i) :=
        Finset.sum_congr rfl fun i _ ↦ map_zsmul φ (x i) (stdBasis d i)
    _ = ∑ i : Fin d, (ε i * x i) • stdBasis d (σ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hφi : φ (stdBasis d i) = ε i • stdBasis d (σ i) := hσ₀ i
        rw [hφi, smul_smul, mul_comm (x i) (ε i)]

end ZdClassification

end Papers.arxiv_2609_15003
