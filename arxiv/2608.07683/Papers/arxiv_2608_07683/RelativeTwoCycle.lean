module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran J. Tessler, Elad Tzalik, "The Structure
   of Cycles in Projective Geometry over $\mathbb{F}_q$", arXiv:2608.07683,
   https://arxiv.org/abs/2608.07683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07683.Basic

/-!
# Quotient Links, Relative Two-Cycle Bound, and Degree-Three Cycle Girth

This module develops quotient links of cycles, the counting identity for quotient links, the
intersection-sensitive lower bound for two-cycles, and the sharp degree-three cycle support lower
bound $[4]_q = q^3 + q^2 + q + 1$, following the beginning of the minimum-support analysis in
*The Structure of Cycles in Projective Geometry over $\mathbb{F}_q$* (arXiv:2608.07683).

## Main declarations

- **Quotient Grassmannian bijection and quotient links**: `quotGrEquiv`,
  `quotGrEquiv_submodule`, `quotGrEquiv_symm_submodule`, `quotGrEquiv_submodule_le_iff`,
  `quotGrEquiv_inf`, `finrank_quotGrEquiv_inf`, `quotGrEquiv_inf_eq_bot_iff`,
  `quotientLink`, `quotientLink_zero`, `quotientLink_apply`, `quotientLink_apply_quotGrEquiv`,
  `quotientLink_eq_sum`, `quotientLink_mem_support_iff`,
  `quotientLink_quotGrEquiv_mem_support_iff`, `quotientLink_support_card`, `quotientLink_ne_zero`,
  `quotientLink_mem_cycles`.
- **Counting quotient links**: `sum_quotientLink_support_card`.
- **Relative two-cycle bound and degree-three cycle girth**: `relative_two_cycle_bound`,
  `three_cycle_support_ge`.

## Source correspondence

- `support.tex`: `quotGrEquiv`, `quotientLink`, `quotientLink_mem_cycles`,
  `quotientLink_ne_zero`.
- `support.tex`: `sum_quotientLink_support_card`.
- `support.tex`: `relative_two_cycle_bound`.
- `support.tex`: `three_cycle_support_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07683

/-! ### 1. Quotient Grassmannian Correspondence and Quotient Links -/

section QuotientGrassmannian

variable {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]

/-- Canonical bijection between $r$-dimensional subspaces of $V$ containing a $1$-space $\ell$
and $(r - 1)$-dimensional subspaces of $V / \ell$, for $1 \le r$. -/
noncomputable def quotGrEquiv {r : ℕ} (hr : 1 ≤ r) (ℓ : Grassmannian Fq 1 V) :
    {U : Grassmannian Fq r V // ℓ.submodule ≤ U.submodule} ≃
      Grassmannian Fq (r - 1) (V ⧸ ℓ.submodule) where
  toFun U :=
    ⟨U.1.submodule.map ℓ.submodule.mkQ,
      inferInstance,
      by rw [Submodule.finrank_map_mkQ_eq U.2, U.1.finrank_submodule, ℓ.finrank_submodule]⟩
  invFun W :=
    let hfin : Module.Finite Fq ↥(W.submodule.comap ℓ.submodule.mkQ) := by
      let U' := W.submodule.comap ℓ.submodule.mkQ
      let f : U' →ₗ[Fq] W.submodule :=
        { toFun := fun x ↦ ⟨ℓ.submodule.mkQ x.1, x.2⟩
          map_add' := fun x y ↦ Subtype.ext (ℓ.submodule.mkQ.map_add x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (ℓ.submodule.mkQ.map_smul c x.1) }
      have hker : LinearMap.ker f = ℓ.submodule.comap U'.subtype := by
        ext ⟨x, hx⟩
        simp [f, Submodule.mem_comap, LinearMap.mem_ker, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
      have hkerFin : Module.Finite Fq (LinearMap.ker f) := by
        rw [hker]
        have hle : ℓ.submodule ≤ U' := Submodule.le_comap_mkQ ℓ.submodule W.submodule
        exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
      have hquotFin : Module.Finite Fq (U' ⧸ LinearMap.ker f) :=
        Module.Finite.equiv (LinearMap.quotKerEquivRange f).symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker f)
    ⟨⟨W.submodule.comap ℓ.submodule.mkQ,
        hfin,
        by
          have hle : ℓ.submodule ≤ W.submodule.comap ℓ.submodule.mkQ :=
            Submodule.le_comap_mkQ ℓ.submodule W.submodule
          have hmap : (W.submodule.comap ℓ.submodule.mkQ).map ℓ.submodule.mkQ = W.submodule :=
            Submodule.map_comap_eq_self ((Submodule.range_mkQ ℓ.submodule).symm ▸ le_top)
          have hdim := Submodule.finrank_map_mkQ_eq hle
          rw [hmap, W.finrank_submodule, ℓ.finrank_submodule] at hdim
          have hmono := Submodule.finrank_mono hle
          rw [ℓ.finrank_submodule] at hmono
          omega⟩,
      Submodule.le_comap_mkQ ℓ.submodule W.submodule⟩
  left_inv U := by
    refine Subtype.ext (Grassmannian.ext ?_)
    change (U.1.submodule.map ℓ.submodule.mkQ).comap ℓ.submodule.mkQ = U.1.submodule
    rw [Submodule.comap_map_mkQ]
    exact sup_eq_right.mpr U.2
  right_inv W := by
    refine Grassmannian.ext ?_
    change (W.submodule.comap ℓ.submodule.mkQ).map ℓ.submodule.mkQ = W.submodule
    exact Submodule.map_comap_eq_self ((Submodule.range_mkQ ℓ.submodule).symm ▸ le_top)

/-- Underlying submodule of `quotGrEquiv` applied to $U$. -/
@[simp, grind =]
theorem quotGrEquiv_submodule {r : ℕ} (hr : 1 ≤ r) (ℓ : Grassmannian Fq 1 V)
    (U : {U : Grassmannian Fq r V // ℓ.submodule ≤ U.submodule}) :
    (quotGrEquiv hr ℓ U).submodule = U.1.submodule.map ℓ.submodule.mkQ := rfl

/-- Underlying submodule of `(quotGrEquiv hr ℓ).symm W`. -/
@[simp, grind =]
theorem quotGrEquiv_symm_submodule {r : ℕ} (hr : 1 ≤ r) (ℓ : Grassmannian Fq 1 V)
    (W : Grassmannian Fq (r - 1) (V ⧸ ℓ.submodule)) :
    ((quotGrEquiv hr ℓ).symm W).1.submodule = W.submodule.comap ℓ.submodule.mkQ := rfl

/-- `quotGrEquiv` preserves and reflects subspace inclusion. -/
theorem quotGrEquiv_submodule_le_iff {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (ℓ : Grassmannian Fq 1 V)
    (U₁ : {U : Grassmannian Fq r₁ V // ℓ.submodule ≤ U.submodule})
    (U₂ : {U : Grassmannian Fq r₂ V // ℓ.submodule ≤ U.submodule}) :
    (quotGrEquiv hr₁ ℓ U₁).submodule ≤ (quotGrEquiv hr₂ ℓ U₂).submodule ↔
      U₁.1.submodule ≤ U₂.1.submodule := by
  change (Submodule.quotPointEquiv ℓ.submodule ⟨U₁.1.submodule, U₁.2⟩ : Submodule Fq _) ≤
      Submodule.quotPointEquiv ℓ.submodule ⟨U₂.1.submodule, U₂.2⟩ ↔ _
  rw [(Submodule.quotPointEquiv ℓ.submodule).le_iff_le]
  rfl

/-- Intersection of quotient subspaces containing $\ell$:
$(U_1 / \ell) \sqcap (U_2 / \ell) = (U_1 \sqcap U_2) / \ell$. -/
theorem quotGrEquiv_inf {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (ℓ : Grassmannian Fq 1 V)
    (U₁ : {U : Grassmannian Fq r₁ V // ℓ.submodule ≤ U.submodule})
    (U₂ : {U : Grassmannian Fq r₂ V // ℓ.submodule ≤ U.submodule}) :
    (quotGrEquiv hr₁ ℓ U₁).submodule ⊓ (quotGrEquiv hr₂ ℓ U₂).submodule =
      (U₁.1.submodule ⊓ U₂.1.submodule).map ℓ.submodule.mkQ := by
  rw [quotGrEquiv_submodule, quotGrEquiv_submodule]
  have hc₁ : (U₁.1.submodule.map ℓ.submodule.mkQ).comap ℓ.submodule.mkQ = U₁.1.submodule := by
    rw [Submodule.comap_map_mkQ]; exact sup_eq_right.mpr U₁.2
  have hc₂ : (U₂.1.submodule.map ℓ.submodule.mkQ).comap ℓ.submodule.mkQ = U₂.1.submodule := by
    rw [Submodule.comap_map_mkQ]; exact sup_eq_right.mpr U₂.2
  have hcom :
      ((U₁.1.submodule.map ℓ.submodule.mkQ) ⊓
        (U₂.1.submodule.map ℓ.submodule.mkQ)).comap ℓ.submodule.mkQ =
      U₁.1.submodule ⊓ U₂.1.submodule := by
    rw [Submodule.comap_inf, hc₁, hc₂]
  rw [← hcom]
  exact (Submodule.map_comap_eq_self ((Submodule.range_mkQ ℓ.submodule).symm ▸ le_top)).symm

/-- Dimension of the intersection of quotient subspaces containing $\ell$:
$\dim((U_1 / \ell) \sqcap (U_2 / \ell)) = \dim(U_1 \sqcap U_2) - 1$. -/
theorem finrank_quotGrEquiv_inf {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (ℓ : Grassmannian Fq 1 V)
    (U₁ : {U : Grassmannian Fq r₁ V // ℓ.submodule ≤ U.submodule})
    (U₂ : {U : Grassmannian Fq r₂ V // ℓ.submodule ≤ U.submodule}) :
    Module.finrank Fq
        ↥((quotGrEquiv hr₁ ℓ U₁).submodule ⊓ (quotGrEquiv hr₂ ℓ U₂).submodule) =
      Module.finrank Fq ↥(U₁.1.submodule ⊓ U₂.1.submodule) - 1 := by
  rw [quotGrEquiv_inf, Submodule.finrank_map_mkQ_eq (le_inf U₁.2 U₂.2), ℓ.finrank_submodule]

/-- Quotient subspaces $(U_1 / \ell)$ and $(U_2 / \ell)$ are disjoint if and only if
$U_1 \sqcap U_2 = \ell$. -/
theorem quotGrEquiv_inf_eq_bot_iff {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (ℓ : Grassmannian Fq 1 V)
    (U₁ : {U : Grassmannian Fq r₁ V // ℓ.submodule ≤ U.submodule})
    (U₂ : {U : Grassmannian Fq r₂ V // ℓ.submodule ≤ U.submodule}) :
    (quotGrEquiv hr₁ ℓ U₁).submodule ⊓ (quotGrEquiv hr₂ ℓ U₂).submodule = ⊥ ↔
      U₁.1.submodule ⊓ U₂.1.submodule = ℓ.submodule := by
  rw [← disjoint_iff, quotGrEquiv_submodule, quotGrEquiv_submodule]
  exact Submodule.disjoint_map_mkQ_iff U₁.2 U₂.2

end QuotientGrassmannian

section QuotientLink

variable {Fq K V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]

/-- The quotient link $\alpha_\ell \in C_{r-1}(V / \ell; K)$ of an $r$-chain $\alpha$ at a
$1$-dimensional subspace $\ell \le V$, defined as $0$ when $r = 0$ and as
$\sum_{U \in \mathrm{supp}(\alpha),\, \ell \le U} \alpha_U [U / \ell]$ when $r \ge 1$. -/
noncomputable def quotientLink [AddCommMonoid K] {r : ℕ} (α : Chain Fq K V r)
    (ℓ : Grassmannian Fq 1 V) : Chain Fq K (V ⧸ ℓ.submodule) (r - 1) :=
  match r with
  | 0 => 0
  | k + 1 =>
    α.comapDomain (fun W ↦ ((quotGrEquiv (Nat.succ_pos k) ℓ).symm W).1)
      (fun _ _ _ _ h ↦ (quotGrEquiv (Nat.succ_pos k) ℓ).symm.injective (Subtype.ext h))

/-- In degree $0$, `quotientLink` vanishes. -/
@[simp]
theorem quotientLink_zero [AddCommMonoid K] (α : Chain Fq K V 0) (ℓ : Grassmannian Fq 1 V) :
    quotientLink α ℓ = 0 := rfl

/-- Coefficient evaluation of `quotientLink` for $1 \le r$. -/
theorem quotientLink_apply [AddCommMonoid K] {r : ℕ} (hr : 1 ≤ r) (α : Chain Fq K V r)
    (ℓ : Grassmannian Fq 1 V) (W : Grassmannian Fq (r - 1) (V ⧸ ℓ.submodule)) :
    quotientLink α ℓ W = α ((quotGrEquiv hr ℓ).symm W).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Coefficient evaluation of `quotientLink` at `quotGrEquiv hr ℓ ⟨U, hℓU⟩` recovers $\alpha_U$. -/
@[simp]
theorem quotientLink_apply_quotGrEquiv [AddCommMonoid K] {r : ℕ} (hr : 1 ≤ r)
    (α : Chain Fq K V r) (ℓ : Grassmannian Fq 1 V) {U : Grassmannian Fq r V}
    (hℓU : ℓ.submodule ≤ U.submodule) :
    quotientLink α ℓ (quotGrEquiv hr ℓ ⟨U, hℓU⟩) = α U := by
  rw [quotientLink_apply hr, Equiv.symm_apply_apply]

/-- Sum expansion of the quotient link over the support of $\alpha$ containing $\ell$. -/
theorem quotientLink_eq_sum [Semiring K] {r : ℕ} (hr : 1 ≤ r) (α : Chain Fq K V r)
    (ℓ : Grassmannian Fq 1 V)
    [DecidablePred fun U : Grassmannian Fq r V ↦ ℓ.submodule ≤ U.submodule] :
    quotientLink α ℓ =
      ∑ U ∈ α.support,
        if h : ℓ.submodule ≤ U.submodule then
          α U • basisChain (quotGrEquiv hr ℓ ⟨U, h⟩)
        else 0 := by
  classical
  ext W
  rw [quotientLink_apply hr, Finset.sum_apply']
  let U₀ : Grassmannian Fq r V := ((quotGrEquiv hr ℓ).symm W).1
  have hℓU₀ : ℓ.submodule ≤ U₀.submodule := ((quotGrEquiv hr ℓ).symm W).2
  have hterm : ∀ U ∈ α.support,
      (if h : ℓ.submodule ≤ U.submodule then
        α U • (basisChain (quotGrEquiv hr ℓ ⟨U, h⟩) : Chain Fq K (V ⧸ ℓ.submodule) (r - 1))
      else 0) W =
      if U = U₀ then α U₀ else 0 := fun U _ ↦ by
    split_ifs with hℓ heq heq
    · subst heq
      have hW : quotGrEquiv hr ℓ ⟨U₀, hℓ⟩ = W := by
        convert (quotGrEquiv hr ℓ).apply_symm_apply W
      simp [Finsupp.smul_apply, smul_eq_mul, hW]
    · have hne : quotGrEquiv hr ℓ ⟨U, hℓ⟩ ≠ W := fun hW ↦ by
        apply heq
        have hsub : (⟨U, hℓ⟩ : {U' : Grassmannian Fq r V // ℓ.submodule ≤ U'.submodule}) =
            (quotGrEquiv hr ℓ).symm W := (quotGrEquiv hr ℓ).eq_symm_apply.mpr hW
        exact congrArg Subtype.val hsub
      simp [Finsupp.smul_apply, smul_eq_mul, basisChain_apply, hne]
    · exact absurd (heq ▸ hℓU₀) hℓ
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact Finsupp.notMem_support_iff.mp hmem

/-- Support membership characterization for `quotientLink`. -/
theorem quotientLink_mem_support_iff [AddCommMonoid K] {r : ℕ} (hr : 1 ≤ r)
    (α : Chain Fq K V r) (ℓ : Grassmannian Fq 1 V)
    (W : Grassmannian Fq (r - 1) (V ⧸ ℓ.submodule)) :
    W ∈ (quotientLink α ℓ).support ↔ ((quotGrEquiv hr ℓ).symm W).1 ∈ α.support := by
  simp only [Finsupp.mem_support_iff, quotientLink_apply hr]

/-- Support membership characterization for `quotientLink` at `quotGrEquiv hr ℓ ⟨U, hℓU⟩`. -/
theorem quotientLink_quotGrEquiv_mem_support_iff [AddCommMonoid K] {r : ℕ} (hr : 1 ≤ r)
    (α : Chain Fq K V r) (ℓ : Grassmannian Fq 1 V) {U : Grassmannian Fq r V}
    (hℓU : ℓ.submodule ≤ U.submodule) :
    quotGrEquiv hr ℓ ⟨U, hℓU⟩ ∈ (quotientLink α ℓ).support ↔ U ∈ α.support := by
  simp only [Finsupp.mem_support_iff, quotientLink_apply_quotGrEquiv hr]

/-- Support size of `quotientLink α ℓ` equals the number of subspaces in `α.support` containing
$\ell$. -/
theorem quotientLink_support_card [AddCommMonoid K] {r : ℕ} (hr : 1 ≤ r)
    (α : Chain Fq K V r) (ℓ : Grassmannian Fq 1 V)
    [DecidablePred fun U : Grassmannian Fq r V ↦ ℓ.submodule ≤ U.submodule] :
    (quotientLink α ℓ).support.card =
      (α.support.filter (fun U ↦ ℓ.submodule ≤ U.submodule)).card := by
  refine Finset.card_bij (fun W _ ↦ ((quotGrEquiv hr ℓ).symm W).1)
    (fun W hW ↦ Finset.mem_filter.mpr
      ⟨(quotientLink_mem_support_iff hr α ℓ W).mp hW, ((quotGrEquiv hr ℓ).symm W).2⟩)
    (fun W₁ _ W₂ _ h ↦ (quotGrEquiv hr ℓ).symm.injective (Subtype.ext h))
    (fun U hU ↦ ?_)
  obtain ⟨hUα, hℓU⟩ := Finset.mem_filter.mp hU
  exact ⟨quotGrEquiv hr ℓ ⟨U, hℓU⟩,
    (quotientLink_quotGrEquiv_mem_support_iff hr α ℓ hℓU).mpr hUα,
    congrArg Subtype.val ((quotGrEquiv hr ℓ).symm_apply_apply ⟨U, hℓU⟩)⟩

/-- Whenever some subspace in `α.support` contains $\ell$, the quotient link $\alpha_\ell$ is
nonzero. -/
theorem quotientLink_ne_zero [AddCommMonoid K] {r : ℕ} (hr : 1 ≤ r) {α : Chain Fq K V r}
    {ℓ : Grassmannian Fq 1 V} (h : ∃ U ∈ α.support, ℓ.submodule ≤ U.submodule) :
    quotientLink α ℓ ≠ 0 := by
  obtain ⟨U, hU, hℓU⟩ := h
  intro h0
  have hmem := (quotientLink_quotGrEquiv_mem_support_iff hr α ℓ hℓU).mpr hU
  rw [h0, Finsupp.support_zero] at hmem
  exact Finset.notMem_empty _ hmem

/-- Quotient links of $r$-cycles ($r \ge 2$) are $(r - 1)$-cycles in the quotient space
$V / \ell$. -/
theorem quotientLink_mem_cycles [Finite Fq] [CommRing K] [FiniteDimensional Fq V] {r : ℕ}
    (hr : 2 ≤ r) {α : Chain Fq K V r} (ℓ : Grassmannian Fq 1 V) (hα : α ∈ cycles Fq K V r) :
    quotientLink α ℓ ∈ cycles Fq K (V ⧸ ℓ.submodule) (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [mem_cycles_iff] at hα ⊢
  ext W
  rw [Finsupp.coe_zero, Pi.zero_apply]
  change ((boundaryMap (k + 1)) (quotientLink α ℓ)) W = 0
  rw [boundaryMap_apply_coeff]
  let P : {P : Grassmannian Fq (k + 1) V // ℓ.submodule ≤ P.submodule} :=
    (quotGrEquiv (Nat.succ_pos k) ℓ).symm W
  have hP0 : boundaryMap (k + 2) α P.1 = 0 := by rw [hα]; rfl
  rw [boundaryMap_apply_coeff] at hP0
  rw [← hP0]
  symm
  refine Finset.sum_bij
    (fun U hU ↦ quotGrEquiv (by omega : 1 ≤ k + 2) ℓ
      ⟨U, P.2.trans (mem_supFinset.mp hU)⟩)
    (fun U hU ↦ ?_) (fun U₁ _ U₂ _ h ↦ ?_) (fun U' hU' ↦ ?_) (fun U hU ↦ ?_)
  · rw [mem_supFinset]
    have hW : W = quotGrEquiv (Nat.succ_pos k) ℓ P :=
      ((quotGrEquiv (Nat.succ_pos k) ℓ).apply_symm_apply W).symm
    rw [hW, quotGrEquiv_submodule_le_iff]
    exact mem_supFinset.mp hU
  · have hsub := (quotGrEquiv (by omega : 1 ≤ k + 2) ℓ).injective h
    exact congrArg Subtype.val hsub
  · let U := (quotGrEquiv (by omega : 1 ≤ k + 2) ℓ).symm U'
    have hPU : P.1.submodule ≤ U.1.submodule := by
      rw [← quotGrEquiv_submodule_le_iff (Nat.succ_pos k) (by omega : 1 ≤ k + 2) ℓ P U]
      change (quotGrEquiv (Nat.succ_pos k) ℓ P).submodule ≤
        (quotGrEquiv (by omega : 1 ≤ k + 2) ℓ U).submodule
      rw [(quotGrEquiv (Nat.succ_pos k) ℓ).apply_symm_apply,
        (quotGrEquiv (by omega : 1 ≤ k + 2) ℓ).apply_symm_apply]
      exact mem_supFinset.mp hU'
    exact ⟨U.1, mem_supFinset.mpr hPU,
      (quotGrEquiv (by omega : 1 ≤ k + 2) ℓ).apply_symm_apply U'⟩
  · exact (quotientLink_apply_quotGrEquiv (by omega : 1 ≤ k + 2) α ℓ
      (P.2.trans (mem_supFinset.mp hU))).symm

end QuotientLink

/-! ### 2. Counting Quotient Links -/

section CountingQuotientLinks

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

private lemma sum_quotientLink_support_card_aux {d : ℕ} (hd : 1 ≤ d) (α : Chain Fq K V d)
    {U₀ : Grassmannian Fq d V} (hU₀ : U₀ ∈ α.support)
    [DecidableEq (Grassmannian Fq d V)] :
    ∑ ℓ ∈ subFinset U₀.submodule 1, (quotientLink α ℓ).support.card =
      qInt (Nat.card Fq) d +
        ∑ U ∈ α.support.erase U₀,
          qInt (Nat.card Fq) (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) := by
  classical
  have h1 : ∑ ℓ ∈ subFinset U₀.submodule 1, (quotientLink α ℓ).support.card =
      ∑ ℓ ∈ subFinset U₀.submodule 1,
        ∑ U ∈ α.support, (if ℓ.submodule ≤ U.submodule then 1 else 0) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [quotientLink_support_card hd α ℓ, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have hterm : ∀ U : Grassmannian Fq d V,
      ∑ ℓ ∈ subFinset U₀.submodule 1, (if ℓ.submodule ≤ U.submodule then 1 else 0) =
        qInt (Nat.card Fq) (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) := fun U ↦ by
    rw [← Finset.card_filter]
    have hfilt : (subFinset U₀.submodule 1).filter (fun ℓ ↦ ℓ.submodule ≤ U.submodule) =
        subFinset (U₀.submodule ⊓ U.submodule) 1 := by
      ext ℓ
      simp only [Finset.mem_filter, mem_subFinset, le_inf_iff]
    rw [hfilt, card_subFinset, ← qInt_eq_qBinom]
  rw [Finset.sum_congr rfl fun U _ ↦ hterm U]
  rw [← Finset.add_sum_erase α.support
    (fun U ↦ qInt (Nat.card Fq) (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule))) hU₀]
  rw [inf_idem, U₀.finrank_submodule]

/-- Double-counting formula for quotient link support sizes: for a $d$-chain $\alpha$
($d \ge 2$) and $U_0 \in \mathrm{supp}(\alpha)$,
$\sum_{\ell \in \mathrm{Gr}_1(U_0)} |\alpha_\ell| = [d]_q +
\sum_{U \in \mathrm{supp}(\alpha) \setminus \{U_0\}} [\dim(U_0 \sqcap U)]_q$. -/
theorem sum_quotientLink_support_card {d : ℕ} (hd : 2 ≤ d) (α : Chain Fq K V d)
    {U₀ : Grassmannian Fq d V} (hU₀ : U₀ ∈ α.support) [DecidableEq (Grassmannian Fq d V)] :
    ∑ ℓ ∈ subFinset U₀.submodule 1, (quotientLink α ℓ).support.card =
      qInt (Nat.card Fq) d +
        ∑ U ∈ α.support.erase U₀,
          qInt (Nat.card Fq) (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) :=
  sum_quotientLink_support_card_aux (by omega) α hU₀

end CountingQuotientLinks

/-! ### 3. Relative Two-Cycle Bound -/

section RelativeTwoCycle

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

private noncomputable def parallelLines (U₀ : Grassmannian Fq 2 V) (H : Grassmannian Fq 3 V)
    (d : Grassmannian Fq 1 V) : Finset (Grassmannian Fq 2 V) :=
  (Set.toFinite
    {U : Grassmannian Fq 2 V |
      U.submodule ≤ H.submodule ∧ U.submodule ⊓ U₀.submodule = d.submodule}).toFinset

private lemma mem_parallelLines {U₀ : Grassmannian Fq 2 V} {H : Grassmannian Fq 3 V}
    {d : Grassmannian Fq 1 V} {U : Grassmannian Fq 2 V} :
    U ∈ parallelLines U₀ H d ↔
      U.submodule ≤ H.submodule ∧ U.submodule ⊓ U₀.submodule = d.submodule :=
  Set.Finite.mem_toFinset _

private lemma card_parallelLines {U₀ : Grassmannian Fq 2 V} {H : Grassmannian Fq 3 V}
    {d : Grassmannian Fq 1 V} (hUH : U₀.submodule ≤ H.submodule)
    (hdU₀ : d.submodule ≤ U₀.submodule) :
    (parallelLines U₀ H d).card = Nat.card Fq := by
  classical
  have heq : parallelLines U₀ H d = (intervalFinset 2 d.submodule H.submodule).erase U₀ := by
    ext U
    simp only [mem_parallelLines, Finset.mem_erase, mem_intervalFinset]
    constructor
    · rintro ⟨hU_H, hU_U₀⟩
      refine ⟨fun heq ↦ ?_, hU_U₀ ▸ inf_le_left, hU_H⟩
      have hdim := congrArg (fun S : Submodule Fq V ↦ Module.finrank Fq S) hU_U₀
      rw [heq, inf_idem, U₀.finrank_submodule, d.finrank_submodule] at hdim
      omega
    · rintro ⟨hne, hdU, hU_H⟩
      refine ⟨hU_H, (Submodule.eq_of_le_of_finrank_eq (le_inf hdU hdU₀) ?_).symm⟩
      have hlt : U.submodule ⊓ U₀.submodule < U₀.submodule := by
        refine lt_of_le_of_ne inf_le_right fun heq ↦ hne (Grassmannian.ext ?_)
        have hle : U₀.submodule ≤ U.submodule := inf_eq_right.mp heq
        exact (Submodule.eq_of_le_of_finrank_eq hle
          (U₀.finrank_submodule.trans U.finrank_submodule.symm)).symm
      have hdim_lt : Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) < 2 :=
        (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq U₀.finrank_submodule
      have hdim_ge : 1 ≤ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) := by
        rw [← d.finrank_submodule]
        exact Submodule.finrank_mono (le_inf hdU hdU₀)
      rw [d.finrank_submodule]
      omega
  have hmem : U₀ ∈ intervalFinset 2 d.submodule H.submodule := mem_intervalFinset.mpr ⟨hdU₀, hUH⟩
  have hcard := card_intervalFinset (hdU₀.trans hUH) (k := 2) (by rw [d.finrank_submodule]; decide)
  rw [H.finrank_submodule, d.finrank_submodule, show 3 - 1 = 2 by omega,
    show 2 - 1 = 1 by omega, ← qInt_eq_qBinom, qInt_two] at hcard
  rw [heq, Finset.card_erase_of_mem hmem, hcard, Nat.add_sub_cancel]

private noncomputable def planeSum (β : Chain Fq K V 2) (U₀ : Grassmannian Fq 2 V)
    (H : Grassmannian Fq 3 V) (d : Grassmannian Fq 1 V) : K :=
  ∑ U ∈ (Set.toFinite
      {U : Grassmannian Fq 2 V |
        U ∈ β.support ∧ U ≠ U₀ ∧ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1 ∧
          U.submodule ≤ H.submodule ∧ U.submodule ⊓ U₀.submodule ≠ d.submodule}).toFinset,
    β U

omit [Finite Fq] [FiniteDimensional Fq V] in
private lemma mem_sub_one_of_le_and_ne {U₀ U : Grassmannian Fq 2 V} {e : Grassmannian Fq 1 V}
    (he : e.submodule ≤ U₀.submodule) (hne : U ≠ U₀) (heU : e.submodule ≤ U.submodule) :
    Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1 ∧
      U.submodule ⊓ U₀.submodule = e.submodule := by
  have hlt : U.submodule ⊓ U₀.submodule < U₀.submodule := by
    refine lt_of_le_of_ne inf_le_right fun heq ↦ hne (Grassmannian.ext ?_)
    exact (Submodule.eq_of_le_of_finrank_eq (inf_eq_right.mp heq)
      (U₀.finrank_submodule.trans U.finrank_submodule.symm)).symm
  have hdim_lt : Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) < 2 :=
    (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq U₀.finrank_submodule
  have hdim_ge : 1 ≤ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) := by
    rw [← e.finrank_submodule]
    exact Submodule.finrank_mono (le_inf heU he)
  have hdim : Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1 := by omega
  refine ⟨hdim, (Submodule.eq_of_le_of_finrank_eq (le_inf heU he) ?_).symm⟩
  rw [e.finrank_submodule, hdim]

private lemma exists_plane_sum_ne_zero (hq : (Nat.card Fq : K) + 1 = 0) {β : Chain Fq K V 2}
    (hβ : β ∈ cycles Fq K V 2) {U₀ : Grassmannian Fq 2 V} (hU₀ : U₀ ∈ β.support)
    {d : Grassmannian Fq 1 V} (hd : d ∈ subFinset U₀.submodule 1) :
    ∃ H ∈ supFinset U₀.submodule 3, planeSum β U₀ H d ≠ 0 := by
  classical
  let Xset := (β.support.erase U₀).filter
    (fun U ↦ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1)
  have hdir : ∀ e ∈ subFinset U₀.submodule 1,
      ∑ U ∈ Xset, (if U.submodule ⊓ U₀.submodule = e.submodule then β U else 0) = - β U₀ := by
    intro e he
    have heU₀ : e.submodule ≤ U₀.submodule := mem_subFinset.mp he
    have hcyc : boundaryMap 2 β e = 0 := by rw [mem_cycles_iff.mp hβ]; rfl
    rw [boundaryMap_apply_coeff] at hcyc
    have hsupp : ∑ U ∈ supFinset e.submodule 2, β U =
        ∑ U ∈ β.support, (if e.submodule ≤ U.submodule then β U else 0) := by
      have h1 : ∑ U ∈ supFinset e.submodule 2, β U =
          ∑ U ∈ β.support ∩ supFinset e.submodule 2, β U := by
        symm
        refine Finset.sum_subset Finset.inter_subset_right fun U _ hU ↦ ?_
        exact Finsupp.notMem_support_iff.mp fun hmem ↦ hU (Finset.mem_inter.mpr ⟨hmem, ‹_›⟩)
      have h2 : ∑ U ∈ β.support, (if e.submodule ≤ U.submodule then β U else 0) =
          ∑ U ∈ β.support.filter (fun U ↦ e.submodule ≤ U.submodule), β U :=
        (Finset.sum_filter _ _).symm
      rw [h1, h2]
      refine Finset.sum_congr (by ext U; simp) fun _ _ ↦ rfl
    rw [hsupp, ← Finset.add_sum_erase β.support _ hU₀] at hcyc
    simp only [heU₀, ↓reduceIte] at hcyc
    have hrest : ∑ U ∈ β.support.erase U₀, (if e.submodule ≤ U.submodule then β U else 0) =
        ∑ U ∈ Xset, (if U.submodule ⊓ U₀.submodule = e.submodule then β U else 0) := by
      have hpart :
          ∑ U ∈ β.support.erase U₀, (if e.submodule ≤ U.submodule then β U else 0) =
            ∑ U ∈ Xset, (if e.submodule ≤ U.submodule then β U else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun U hU hUX ↦ ?_
        split_ifs with heU
        · obtain ⟨hne, -⟩ := Finset.mem_erase.mp hU
          exact absurd (Finset.mem_filter.mpr ⟨hU, (mem_sub_one_of_le_and_ne heU₀ hne heU).1⟩)
            hUX
        · rfl
      rw [hpart]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      obtain ⟨hUer, _⟩ := Finset.mem_filter.mp hU
      have hne : U ≠ U₀ := (Finset.mem_erase.mp hUer).1
      by_cases heU : e.submodule ≤ U.submodule
      · simp [heU, (mem_sub_one_of_le_and_ne heU₀ hne heU).2]
      · have hne_inf : U.submodule ⊓ U₀.submodule ≠ e.submodule := fun heq ↦
          heU (heq ▸ inf_le_left)
        simp [heU, hne_inf]
    rw [hrest] at hcyc
    exact eq_neg_of_add_eq_zero_right hcyc
  let D' := (subFinset U₀.submodule 1).erase d
  have hD'card : D'.card = Nat.card Fq := by
    have hDcard : (subFinset U₀.submodule 1).card = Nat.card Fq + 1 := by
      rw [card_subFinset, U₀.finrank_submodule, ← qInt_eq_qBinom, qInt_two]
    rw [Finset.card_erase_of_mem hd, hDcard, Nat.add_sub_cancel]
  have hsum_e : ∑ e ∈ D', ∑ U ∈ Xset,
      (if U.submodule ⊓ U₀.submodule = e.submodule then β U else 0) = β U₀ := by
    have hrhs : ∑ _e ∈ D', (- β U₀) = β U₀ := by
      rw [Finset.sum_const, hD'card, nsmul_eq_mul]
      have hqneg : (Nat.card Fq : K) = -1 := eq_neg_of_add_eq_zero_left hq
      rw [hqneg, neg_one_mul, neg_neg]
    rw [← hrhs]
    exact Finset.sum_congr rfl fun e he ↦ hdir e (Finset.mem_erase.mp he).2
  let S := Xset.filter (fun U ↦ U.submodule ⊓ U₀.submodule ≠ d.submodule)
  have hsum_S : ∑ U ∈ S, β U = β U₀ := by
    rw [← hsum_e, Finset.sum_comm]
    have hX : ∑ U ∈ Xset, ∑ e ∈ D',
        (if U.submodule ⊓ U₀.submodule = e.submodule then β U else 0) =
        ∑ U ∈ S, ∑ e ∈ D',
          (if U.submodule ⊓ U₀.submodule = e.submodule then β U else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun U _ hUS ↦ ?_
      refine Finset.sum_eq_zero fun e he ↦ ?_
      split_ifs with heq
      · exfalso
        apply hUS
        refine Finset.mem_filter.mpr ⟨‹_›, fun hsub ↦ ?_⟩
        exact (Finset.mem_erase.mp he).1 (Grassmannian.ext (heq.symm.trans hsub))
      · rfl
    rw [hX]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    obtain ⟨hUX, hUd⟩ := Finset.mem_filter.mp hU
    have hdim1 : Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1 :=
      (Finset.mem_filter.mp hUX).2
    let eU : Grassmannian Fq 1 V := ⟨U.submodule ⊓ U₀.submodule, inferInstance, hdim1⟩
    have heU : eU ∈ D' := Finset.mem_erase.mpr
      ⟨fun heq ↦ hUd (congrArg Grassmannian.submodule heq), mem_subFinset.mpr inf_le_right⟩
    have hterm : ∀ e ∈ D',
        (if U.submodule ⊓ U₀.submodule = e.submodule then β U else 0) =
        if e = eU then β U else 0 := fun e _ ↦ by
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Grassmannian.ext h1.symm) h2
      · exact absurd (congrArg Grassmannian.submodule h2.symm) h1
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [heU]
  have hplanes : ∑ H ∈ supFinset U₀.submodule 3, planeSum β U₀ H d = ∑ U ∈ S, β U := by
    have hplane_eq : ∀ H : Grassmannian Fq 3 V,
        planeSum β U₀ H d = ∑ U ∈ S, (if U.submodule ≤ H.submodule then β U else 0) :=
      fun H ↦ by
        rw [planeSum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext U
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
          Finset.mem_erase, Xset, S]
        tauto
    simp_rw [hplane_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hUX := (Finset.mem_filter.mp hU).1
    have hdim1 : Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1 :=
      (Finset.mem_filter.mp hUX).2
    have hdim_sup : Module.finrank Fq ↥(U.submodule ⊔ U₀.submodule) = 3 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U.submodule U₀.submodule
      rw [U.finrank_submodule, U₀.finrank_submodule, hdim1] at hgrass
      omega
    let HU : Grassmannian Fq 3 V := ⟨U.submodule ⊔ U₀.submodule, inferInstance, hdim_sup⟩
    have hHU : HU ∈ supFinset U₀.submodule 3 := mem_supFinset.mpr le_sup_right
    have hterm : ∀ H ∈ supFinset U₀.submodule 3,
        (if U.submodule ≤ H.submodule then β U else 0) = if H = HU then β U else 0 :=
      fun H hH ↦ by
        have hU₀H : U₀.submodule ≤ H.submodule := mem_supFinset.mp hH
        split_ifs with hUH hEq hEq
        · rfl
        · exfalso
          apply hEq
          refine Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq (sup_le hUH hU₀H) ?_).symm
          exact hdim_sup.trans H.finrank_submodule.symm
        · exact absurd (le_sup_left.trans_eq (congrArg Grassmannian.submodule hEq.symm)) hUH
        · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hHU]
  rw [hsum_S] at hplanes
  have hne0 : ∑ H ∈ supFinset U₀.submodule 3, planeSum β U₀ H d ≠ 0 := by
    rw [hplanes]
    exact Finsupp.mem_support_iff.mp hU₀
  obtain ⟨H, hH, hHT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  exact ⟨H, hH, hHT⟩

private lemma parallel_line_mem_or_meets_skew {β : Chain Fq K V 2} (hβ : β ∈ cycles Fq K V 2)
    {U₀ : Grassmannian Fq 2 V} {H : Grassmannian Fq 3 V} (hUH : U₀.submodule ≤ H.submodule)
    {d : Grassmannian Fq 1 V} (hd : d ∈ subFinset U₀.submodule 1)
    (hT : planeSum β U₀ H d ≠ 0) {U : Grassmannian Fq 2 V} (hU : U ∈ parallelLines U₀ H d) :
    (U ∈ β.support ∧ U ≠ U₀ ∧ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1) ∨
      ∃ W ∈ β.support, W.submodule ⊓ U₀.submodule = ⊥ ∧
        ∃ r ∈ subFinset U.submodule 1,
          ¬ r.submodule ≤ U₀.submodule ∧ r.submodule ≤ W.submodule := by
  classical
  rw [or_iff_not_imp_left]
  intro hnot
  obtain ⟨hU_H, hU_U₀⟩ := mem_parallelLines.mp hU
  have hdU₀ : d.submodule ≤ U₀.submodule := mem_subFinset.mp hd
  have hUne : U ≠ U₀ := fun heq ↦ by
    have hdim := congrArg (fun S : Submodule Fq V ↦ Module.finrank Fq S) hU_U₀
    rw [heq, inf_idem, U₀.finrank_submodule, d.finrank_submodule] at hdim
    omega
  have hUdim : Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1 := by
    rw [hU_U₀, d.finrank_submodule]
  have hUnot : U ∉ β.support := fun hmem ↦ hnot ⟨hmem, hUne, hUdim⟩
  let A := (subFinset U.submodule 1).filter (fun r ↦ ¬ r.submodule ≤ U₀.submodule)
  have hsum_zero :
      ∑ W ∈ β.support, ∑ r ∈ A, (if r.submodule ≤ W.submodule then β W else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hcyc : boundaryMap 2 β r = 0 := by rw [mem_cycles_iff.mp hβ]; rfl
    rw [boundaryMap_apply_coeff] at hcyc
    have heq : ∑ W ∈ β.support, (if r.submodule ≤ W.submodule then β W else 0) =
        ∑ W ∈ supFinset r.submodule 2, β W := by
      rw [← Finset.sum_filter]
      have h1 : ∑ W ∈ supFinset r.submodule 2, β W =
          ∑ W ∈ β.support ∩ supFinset r.submodule 2, β W := by
        symm
        refine Finset.sum_subset Finset.inter_subset_right fun W _ hW ↦ ?_
        exact Finsupp.notMem_support_iff.mp fun hmem ↦ hW (Finset.mem_inter.mpr ⟨hmem, ‹_›⟩)
      rw [h1]
      refine Finset.sum_congr (by ext W; simp) fun _ _ ↦ rfl
    rw [heq, hcyc]
  let Xother := β.support.filter
    (fun W ↦ W ≠ U₀ ∧ Module.finrank Fq ↥(W.submodule ⊓ U₀.submodule) = 1 ∧
      W.submodule ≤ H.submodule ∧ W.submodule ⊓ U₀.submodule ≠ d.submodule)
  let Yset := β.support.filter (fun W ↦ W.submodule ⊓ U₀.submodule = ⊥)
  have hXother : ∀ W ∈ Xother,
      ∑ r ∈ A, (if r.submodule ≤ W.submodule then β W else 0) = β W := by
    intro W hW
    obtain ⟨hWβ, hWne, hWdim1, hWH, hWd⟩ := Finset.mem_filter.mp hW
    have hWneU : W ≠ U := fun heq ↦ hWd (heq ▸ hU_U₀)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W.submodule U.submodule
    have hsup_le : Module.finrank Fq ↥(W.submodule ⊔ U.submodule) ≤ 3 := by
      rw [← H.finrank_submodule]
      exact Submodule.finrank_mono (sup_le hWH hU_H)
    rw [W.finrank_submodule, U.finrank_submodule] at hgrass
    have hinf_lt : Module.finrank Fq ↥(W.submodule ⊓ U.submodule) < 2 := by
      have hlt : W.submodule ⊓ U.submodule < U.submodule :=
        lt_of_le_of_ne inf_le_right fun heq ↦ hWneU (Grassmannian.ext
          (Submodule.eq_of_le_of_finrank_eq (inf_eq_right.mp heq)
            (U.finrank_submodule.trans W.finrank_submodule.symm)).symm)
      exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq U.finrank_submodule
    have hinf_dim : Module.finrank Fq ↥(W.submodule ⊓ U.submodule) = 1 := by omega
    let r₀ : Grassmannian Fq 1 V := ⟨W.submodule ⊓ U.submodule, inferInstance, hinf_dim⟩
    have hr₀A : r₀ ∈ A := by
      refine Finset.mem_filter.mpr ⟨mem_subFinset.mpr inf_le_right, fun hr₀U₀ ↦ hWd ?_⟩
      have hr₀d : r₀.submodule ≤ d.submodule := hU_U₀ ▸ le_inf inf_le_right hr₀U₀
      have hr₀eqd : r₀.submodule = d.submodule := Submodule.eq_of_le_of_finrank_eq hr₀d
        (by rw [r₀.finrank_submodule, d.finrank_submodule])
      have hdW : d.submodule ≤ W.submodule ⊓ U₀.submodule :=
        le_inf (hr₀eqd ▸ inf_le_left) hdU₀
      exact (Submodule.eq_of_le_of_finrank_eq hdW
        (by rw [d.finrank_submodule, hWdim1])).symm
    have hterm : ∀ r ∈ A,
        (if r.submodule ≤ W.submodule then β W else 0) = if r = r₀ then β W else 0 :=
      fun r hr ↦ by
        have hrU : r.submodule ≤ U.submodule := mem_subFinset.mp (Finset.mem_filter.mp hr).1
        split_ifs with hrW heq heq
        · rfl
        · exfalso
          apply heq
          refine Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq (le_inf hrW hrU) ?_)
          rw [r.finrank_submodule, r₀.finrank_submodule]
        · have hle : r.submodule ≤ r₀.submodule :=
            le_of_eq (congrArg Grassmannian.submodule heq)
          exact absurd (hle.trans inf_le_left) hrW
        · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hr₀A]
  have hother_zero : ∀ W ∈ β.support, W ∉ Xother → W ∉ Yset →
      ∑ r ∈ A, (if r.submodule ≤ W.submodule then β W else 0) = 0 := by
    intro W hWβ hWX hWY
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨hrU, hrU₀⟩ := Finset.mem_filter.mp hr
    have hrU' : r.submodule ≤ U.submodule := mem_subFinset.mp hrU
    split_ifs with hrW
    · exfalso
      have hWneU₀ : W ≠ U₀ := fun heq ↦ hrU₀ (heq ▸ hrW)
      have hWneU : W ≠ U := fun heq ↦ hUnot (heq ▸ hWβ)
      have hdim_le : Module.finrank Fq ↥(W.submodule ⊓ U₀.submodule) ≤ 2 := by
        have hle := Submodule.finrank_mono
          (inf_le_right : W.submodule ⊓ U₀.submodule ≤ U₀.submodule)
        rwa [U₀.finrank_submodule] at hle
      have hdim_ne2 : Module.finrank Fq ↥(W.submodule ⊓ U₀.submodule) ≠ 2 := fun heq ↦ by
        apply hWneU₀
        refine Grassmannian.ext ?_
        have h1 : W.submodule ⊓ U₀.submodule = W.submodule :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans W.finrank_submodule.symm)
        have h2 : W.submodule ⊓ U₀.submodule = U₀.submodule :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans U₀.finrank_submodule.symm)
        exact h1.symm.trans h2
      have hdim_ne0 : Module.finrank Fq ↥(W.submodule ⊓ U₀.submodule) ≠ 0 := fun heq ↦
        hWY (Finset.mem_filter.mpr ⟨hWβ, Submodule.finrank_eq_zero.mp heq⟩)
      have hWdim1 : Module.finrank Fq ↥(W.submodule ⊓ U₀.submodule) = 1 := by omega
      have hWH : W.submodule ≤ H.submodule := by
        have hnot_le : ¬ r.submodule ≤ W.submodule ⊓ U₀.submodule := fun hle ↦
          hrU₀ (hle.trans inf_le_right)
        have hsup_dim := Submodule.finrank_sup_of_finrank_eq_one r.finrank_submodule hnot_le
        rw [hWdim1] at hsup_dim
        have hsup_le : (W.submodule ⊓ U₀.submodule) ⊔ r.submodule ≤ W.submodule :=
          sup_le inf_le_left hrW
        have hWeq : (W.submodule ⊓ U₀.submodule) ⊔ r.submodule = W.submodule :=
          Submodule.eq_of_le_of_finrank_eq hsup_le (hsup_dim.trans W.finrank_submodule.symm)
        rw [← hWeq]
        exact sup_le (inf_le_right.trans hUH) (hrU'.trans hU_H)
      have hWd : W.submodule ⊓ U₀.submodule ≠ d.submodule := fun heq ↦ by
        apply hWneU
        have hnot_le : ¬ r.submodule ≤ d.submodule := fun hle ↦ hrU₀ (hle.trans hdU₀)
        have hsup_dim := Submodule.finrank_sup_of_finrank_eq_one r.finrank_submodule hnot_le
        rw [d.finrank_submodule] at hsup_dim
        have hdW : d.submodule ≤ W.submodule := heq ▸ inf_le_left
        have hdU : d.submodule ≤ U.submodule := hU_U₀ ▸ inf_le_left
        have hWeq : d.submodule ⊔ r.submodule = W.submodule :=
          Submodule.eq_of_le_of_finrank_eq (sup_le hdW hrW)
            (hsup_dim.trans W.finrank_submodule.symm)
        have hUeq : d.submodule ⊔ r.submodule = U.submodule :=
          Submodule.eq_of_le_of_finrank_eq (sup_le hdU hrU')
            (hsup_dim.trans U.finrank_submodule.symm)
        exact Grassmannian.ext (hWeq.symm.trans hUeq)
      exact hWX (Finset.mem_filter.mpr ⟨hWβ, hWneU₀, hWdim1, hWH, hWd⟩)
    · rfl
  have hdisj : Disjoint Xother Yset := Finset.disjoint_filter.mpr fun W _ h1 h2 ↦ by
    rw [h2, finrank_bot] at h1
    exact absurd h1.2.1 (by decide)
  have hsub : Xother ∪ Yset ⊆ β.support := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsplit : ∑ W ∈ β.support, ∑ r ∈ A, (if r.submodule ≤ W.submodule then β W else 0) =
      (∑ W ∈ Xother, ∑ r ∈ A, (if r.submodule ≤ W.submodule then β W else 0)) +
        ∑ W ∈ Yset, ∑ r ∈ A, (if r.submodule ≤ W.submodule then β W else 0) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset hsub fun W hWβ hWnot ↦ ?_
    rw [Finset.mem_union, not_or] at hWnot
    exact hother_zero W hWβ hWnot.1 hWnot.2
  rw [hsplit] at hsum_zero
  have hXsum : ∑ W ∈ Xother, ∑ r ∈ A, (if r.submodule ≤ W.submodule then β W else 0) =
      planeSum β U₀ H d := by
    rw [Finset.sum_congr rfl hXother, planeSum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext W
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Xother]
  rw [hXsum] at hsum_zero
  have hYne0 : ∑ W ∈ Yset, ∑ r ∈ A, (if r.submodule ≤ W.submodule then β W else 0) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hsum_zero
    exact hT hsum_zero
  obtain ⟨W, hWY, hWne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hYne0
  obtain ⟨r, hrA, hrne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWne0
  obtain ⟨hWβ, hWU₀⟩ := Finset.mem_filter.mp hWY
  obtain ⟨hrU, hrU₀⟩ := Finset.mem_filter.mp hrA
  refine ⟨W, hWβ, hWU₀, r, hrU, hrU₀, ?_⟩
  by_contra hrW
  simp [hrW] at hrne0

/-- Intersection-sensitive lower bound for two-cycles: for a two-cycle $\beta \in Z_2(V)$ over a
ring $K$ with $(q + 1) 1_K = 0$ and $U_0 \in \mathrm{supp}(\beta)$,
if $\mathcal{X}$ consists of lines in $\mathrm{supp}(\beta) \setminus \{U_0\}$ meeting $U_0$ in
a point and $\mathcal{Y}$ consists of lines in $\mathrm{supp}(\beta)$ skew to $U_0$, then
$|\mathcal{X}| + (q + 1)|\mathcal{Y}| \ge q(q + 1)$. -/
theorem relative_two_cycle_bound (hq : (Nat.card Fq : K) + 1 = 0)
    {β : Chain Fq K V 2} (hβ : β ∈ cycles Fq K V 2) {U₀ : Grassmannian Fq 2 V}
    (hU₀ : U₀ ∈ β.support) [DecidableEq (Grassmannian Fq 2 V)]
    [DecidablePred fun U : Grassmannian Fq 2 V ↦ U.submodule ⊓ U₀.submodule = ⊥] :
    Nat.card Fq * (Nat.card Fq + 1) ≤
      ((β.support.erase U₀).filter
          (fun U ↦ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1)).card +
        (Nat.card Fq + 1) *
          (β.support.filter (fun U ↦ U.submodule ⊓ U₀.submodule = ⊥)).card := by
  classical
  let D := subFinset U₀.submodule 1
  have hDcard : D.card = Nat.card Fq + 1 := by
    rw [card_subFinset, U₀.finrank_submodule, ← qInt_eq_qBinom, qInt_two]
  have hchoose : ∀ d : D, ∃ H ∈ supFinset U₀.submodule 3, planeSum β U₀ H d.1 ≠ 0 :=
    fun d ↦ exists_plane_sum_ne_zero hq hβ hU₀ d.2
  let Hmap : D → Grassmannian Fq 3 V := fun d ↦ Classical.choose (hchoose d)
  have hHsup : ∀ d : D, U₀.submodule ≤ (Hmap d).submodule :=
    fun d ↦ mem_supFinset.mp (Classical.choose_spec (hchoose d)).1
  have hHT : ∀ d : D, planeSum β U₀ (Hmap d) d.1 ≠ 0 :=
    fun d ↦ (Classical.choose_spec (hchoose d)).2
  let P := D.attach.sigma (fun d ↦ parallelLines U₀ (Hmap d) d.1)
  have hPcard : P.card = Nat.card Fq * (Nat.card Fq + 1) := by
    rw [Finset.card_sigma]
    have hconst : ∀ d ∈ D.attach, (parallelLines U₀ (Hmap d) d.1).card = Nat.card Fq :=
      fun d _ ↦ card_parallelLines (hHsup d) (mem_subFinset.mp d.2)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, hDcard, smul_eq_mul,
      Nat.mul_comm]
  let X := (β.support.erase U₀).filter
    (fun U ↦ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1)
  let Y := β.support.filter (fun U ↦ U.submodule ⊓ U₀.submodule = ⊥)
  let P₁ := P.filter (fun p ↦ p.2 ∈ X)
  let P₂ := P.filter (fun p ↦ p.2 ∉ X)
  have hPsplit : P.card = P₁.card + P₂.card :=
    (P.card_filter_add_card_filter_not (fun p ↦ p.2 ∈ X)).symm
  have hP₁ : P₁.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.2)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2) ?_
    rintro ⟨d₁, U₁⟩ hp₁ ⟨d₂, U₂⟩ hp₂ hUeq
    dsimp only at hUeq
    subst hUeq
    have hp₁' := Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1
    have hp₂' := Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1
    have hd₁ : U₁.submodule ⊓ U₀.submodule = d₁.1.submodule := (mem_parallelLines.mp hp₁'.2).2
    have hd₂ : U₁.submodule ⊓ U₀.submodule = d₂.1.submodule := (mem_parallelLines.mp hp₂'.2).2
    have hdeq : d₁ = d₂ := Subtype.ext (Grassmannian.ext (hd₁.symm.trans hd₂))
    subst hdeq
    rfl
  have hskew : ∀ p ∈ P₂,
      ∃ W ∈ Y, ∃ r ∈ subFinset p.2.submodule 1,
        ¬ r.submodule ≤ U₀.submodule ∧ r.submodule ≤ W.submodule := by
    rintro ⟨d, U⟩ hp₂
    have hp := Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1
    have hnotX : U ∉ X := (Finset.mem_filter.mp hp₂).2
    rcases parallel_line_mem_or_meets_skew hβ (hHsup d) d.2 (hHT d) hp.2 with hU_in | hmeet
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hU_in.2.1, hU_in.1⟩, hU_in.2.2⟩)
        hnotX
    · obtain ⟨W, hWβ, hWU₀, r, hrU, hrU₀, hrW⟩ := hmeet
      exact ⟨W, Finset.mem_filter.mpr ⟨hWβ, hWU₀⟩, r, hrU, hrU₀, hrW⟩
  let Wmap : P₂ → Grassmannian Fq 2 V := fun p ↦ Classical.choose (hskew p.1 p.2)
  let rmap : P₂ → Grassmannian Fq 1 V :=
    fun p ↦ Classical.choose (Classical.choose_spec (hskew p.1 p.2)).2
  have hW_in : ∀ p : P₂, Wmap p ∈ Y := fun p ↦ (Classical.choose_spec (hskew p.1 p.2)).1
  have hr_in : ∀ p : P₂, rmap p ∈ subFinset p.1.2.submodule 1 :=
    fun p ↦ (Classical.choose_spec (Classical.choose_spec (hskew p.1 p.2)).2).1
  have hr_not : ∀ p : P₂, ¬ (rmap p).submodule ≤ U₀.submodule :=
    fun p ↦ (Classical.choose_spec (Classical.choose_spec (hskew p.1 p.2)).2).2.1
  have hr_W : ∀ p : P₂, (rmap p).submodule ≤ (Wmap p).submodule :=
    fun p ↦ (Classical.choose_spec (Classical.choose_spec (hskew p.1 p.2)).2).2.2
  have hP₂ : P₂.card ≤ (Nat.card Fq + 1) * Y.card := by
    have hDY : (D ×ˢ Y).card = (Nat.card Fq + 1) * Y.card := by
      rw [Finset.card_product, hDcard]
    rw [← hDY, ← Fintype.card_coe P₂, ← Fintype.card_coe (D ×ˢ Y)]
    refine Fintype.card_le_of_injective
      (fun p : P₂ ↦ (⟨(p.1.1.1, Wmap p), Finset.mem_product.mpr ⟨p.1.1.2, hW_in p⟩⟩ :
        ↥(D ×ˢ Y))) ?_
    rintro ⟨⟨d₁, U₁⟩, hp₁⟩ ⟨⟨d₂, U₂⟩, hp₂⟩ heq
    have hpair := Subtype.ext_iff.mp heq
    obtain ⟨hd_eq, hW_eq⟩ := Prod.mk.inj hpair
    dsimp only at hd_eq hW_eq
    have hd₁₂ : d₁ = d₂ := Subtype.ext hd_eq
    subst hd₁₂
    have hU₁ : U₁ ∈ parallelLines U₀ (Hmap d₁) d₁.1 :=
      (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2
    have hU₂ : U₂ ∈ parallelLines U₀ (Hmap d₁) d₁.1 :=
      (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2
    let p₁ : P₂ := ⟨⟨d₁, U₁⟩, hp₁⟩
    let p₂ : P₂ := ⟨⟨d₁, U₂⟩, hp₂⟩
    let W := Wmap p₁
    have hWY : W ∈ Y := hW_in p₁
    have hWU₀ : W.submodule ⊓ U₀.submodule = ⊥ := (Finset.mem_filter.mp hWY).2
    let r₁ := rmap p₁
    let r₂ := rmap p₂
    have hr₁_U₁ : r₁.submodule ≤ U₁.submodule := mem_subFinset.mp (hr_in p₁)
    have hr₂_U₂ : r₂.submodule ≤ U₂.submodule := mem_subFinset.mp (hr_in p₂)
    have hr₁_not : ¬ r₁.submodule ≤ U₀.submodule := hr_not p₁
    have hr₁_W : r₁.submodule ≤ W.submodule := hr_W p₁
    have hr₂_W : r₂.submodule ≤ W.submodule := by
      change r₂.submodule ≤ (Wmap p₁).submodule
      rw [hW_eq]
      exact hr_W p₂
    have hr₁_H : r₁.submodule ≤ (Hmap d₁).submodule := hr₁_U₁.trans (mem_parallelLines.mp hU₁).1
    have hr₂_H : r₂.submodule ≤ (Hmap d₁).submodule := hr₂_U₂.trans (mem_parallelLines.mp hU₂).1
    have hnot_WH : ¬ W.submodule ≤ (Hmap d₁).submodule := fun hWH ↦ by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W.submodule U₀.submodule
      have hsup_le : Module.finrank Fq ↥(W.submodule ⊔ U₀.submodule) ≤ 3 := by
        rw [← (Hmap d₁).finrank_submodule]
        exact Submodule.finrank_mono (sup_le hWH (hHsup d₁))
      rw [W.finrank_submodule, U₀.finrank_submodule, hWU₀, finrank_bot, add_zero] at hgrass
      omega
    have hlt_WH : W.submodule ⊓ (Hmap d₁).submodule < W.submodule :=
      lt_of_le_of_ne inf_le_left fun h ↦ hnot_WH (inf_eq_left.mp h)
    have hdim_WH_lt : Module.finrank Fq ↥(W.submodule ⊓ (Hmap d₁).submodule) < 2 :=
      (Submodule.finrank_lt_finrank_of_lt hlt_WH).trans_eq W.finrank_submodule
    have hdim_WH_ge : 1 ≤ Module.finrank Fq ↥(W.submodule ⊓ (Hmap d₁).submodule) := by
      rw [← r₁.finrank_submodule]
      exact Submodule.finrank_mono (le_inf hr₁_W hr₁_H)
    have hdim_WH : Module.finrank Fq ↥(W.submodule ⊓ (Hmap d₁).submodule) = 1 := by omega
    have hr₁_eq : r₁.submodule = W.submodule ⊓ (Hmap d₁).submodule :=
      Submodule.eq_of_le_of_finrank_eq (le_inf hr₁_W hr₁_H)
        (r₁.finrank_submodule.trans hdim_WH.symm)
    have hr₂_eq : r₂.submodule = W.submodule ⊓ (Hmap d₁).submodule :=
      Submodule.eq_of_le_of_finrank_eq (le_inf hr₂_W hr₂_H)
        (r₂.finrank_submodule.trans hdim_WH.symm)
    have hr₁_U₂ : r₁.submodule ≤ U₂.submodule := hr₁_eq ▸ hr₂_eq.symm ▸ hr₂_U₂
    have hd_U₁ : d₁.1.submodule ≤ U₁.submodule := (mem_parallelLines.mp hU₁).2 ▸ inf_le_left
    have hd_U₂ : d₁.1.submodule ≤ U₂.submodule := (mem_parallelLines.mp hU₂).2 ▸ inf_le_left
    have hnot_r₁_d₁ : ¬ r₁.submodule ≤ d₁.1.submodule :=
      fun hle ↦ hr₁_not (hle.trans (mem_subFinset.mp d₁.2))
    have hsup_dim := Submodule.finrank_sup_of_finrank_eq_one r₁.finrank_submodule hnot_r₁_d₁
    rw [d₁.1.finrank_submodule] at hsup_dim
    have hU₁_eq : d₁.1.submodule ⊔ r₁.submodule = U₁.submodule :=
      Submodule.eq_of_le_of_finrank_eq (sup_le hd_U₁ hr₁_U₁)
        (hsup_dim.trans U₁.finrank_submodule.symm)
    have hU₂_eq : d₁.1.submodule ⊔ r₁.submodule = U₂.submodule :=
      Submodule.eq_of_le_of_finrank_eq (sup_le hd_U₂ hr₁_U₂)
        (hsup_dim.trans U₂.finrank_submodule.symm)
    have hUeq : U₁ = U₂ := Grassmannian.ext (hU₁_eq.symm.trans hU₂_eq)
    subst hUeq
    rfl
  rw [← hPcard, hPsplit]
  have hXeq : X.card = ((β.support.erase U₀).filter
      (fun U ↦ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1)).card :=
    congrArg Finset.card (by ext U; simp [X])
  have hYeq : Y.card = (β.support.filter (fun U ↦ U.submodule ⊓ U₀.submodule = ⊥)).card :=
    congrArg Finset.card (by ext U; simp [Y])
  rw [← hXeq, ← hYeq]
  omega

end RelativeTwoCycle

/-! ### 4. The Degree-Three Case -/

section DegreeThree

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

/-- Sharp minimum support bound in degree $3$: over any ring $K$ with $(q + 1) 1_K = 0$, every
nonzero $3$-cycle $\alpha \in Z_3(V)$ satisfies $|\alpha| \ge [4]_q = q^3 + q^2 + q + 1$. -/
theorem three_cycle_support_ge (hq : (Nat.card Fq : K) + 1 = 0)
    {α : Chain Fq K V 3} (hα0 : α ≠ 0) (hα : α ∈ cycles Fq K V 3) :
    qInt (Nat.card Fq) 4 ≤ α.support.card := by
  classical
  obtain ⟨U₀, hU₀⟩ := Finsupp.support_nonempty_iff.mpr hα0
  let S₁ := (α.support.erase U₀).filter
    (fun U ↦ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1)
  let S₂ := (α.support.erase U₀).filter
    (fun U ↦ Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 2)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun U _ h1 h2 ↦ by omega
  have hsub : S₁ ∪ S₂ ⊆ α.support.erase U₀ :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_le : 1 + S₁.card + S₂.card ≤ α.support.card := by
    have h1 : S₁.card + S₂.card ≤ (α.support.erase U₀).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have h2 : (α.support.erase U₀).card = α.support.card - 1 := Finset.card_erase_of_mem hU₀
    have h3 : 1 ≤ α.support.card := Finset.card_pos.mpr ⟨U₀, hU₀⟩
    omega
  have hrel_all : ∀ ℓ ∈ subFinset U₀.submodule 1,
      Nat.card Fq * (Nat.card Fq + 1) ≤
        (S₂.filter (fun U ↦ ℓ.submodule ≤ U.submodule)).card +
          (Nat.card Fq + 1) * (S₁.filter (fun U ↦ U.submodule ⊓ U₀.submodule = ℓ.submodule)).card :=
    fun ℓ hℓ ↦ by
      have hℓU₀ : ℓ.submodule ≤ U₀.submodule := mem_subFinset.mp hℓ
      let β := quotientLink α ℓ
      have hβ : β ∈ cycles Fq K (V ⧸ ℓ.submodule) 2 :=
        quotientLink_mem_cycles (by decide : 2 ≤ 3) ℓ hα
      let U₀' : Grassmannian Fq 2 (V ⧸ ℓ.submodule) :=
        quotGrEquiv (by decide : 1 ≤ 3) ℓ ⟨U₀, hℓU₀⟩
      have hU₀' : U₀' ∈ β.support :=
        (quotientLink_quotGrEquiv_mem_support_iff (by decide : 1 ≤ 3) α ℓ hℓU₀).mpr hU₀
      have hrel := relative_two_cycle_bound hq hβ hU₀'
      have hXcard :
          ((β.support.erase U₀').filter
              (fun W ↦ Module.finrank Fq ↥(W.submodule ⊓ U₀'.submodule) = 1)).card =
            (S₂.filter (fun U ↦ ℓ.submodule ≤ U.submodule)).card := by
        refine Finset.card_bij (fun W _ ↦ ((quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm W).1)
          (fun W hW ↦ ?_) (fun W₁ _ W₂ _ h ↦ ?_) (fun U hU ↦ ?_)
        · obtain ⟨hWer, hWdim⟩ := Finset.mem_filter.mp hW
          obtain ⟨hWne, hWβ⟩ := Finset.mem_erase.mp hWer
          let Usub := (quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm W
          have hUα : Usub.1 ∈ α.support := (quotientLink_mem_support_iff (by decide : 1 ≤ 3)
            α ℓ W).mp hWβ
          have hUne : Usub.1 ≠ U₀ := fun heq ↦ hWne (by
            have hsub : Usub = ⟨U₀, hℓU₀⟩ := Subtype.ext heq
            exact ((quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm_apply_eq.mp hsub))
          have hW_eq : W = quotGrEquiv (by decide : 1 ≤ 3) ℓ Usub :=
            ((quotGrEquiv (by decide : 1 ≤ 3) ℓ).apply_symm_apply W).symm
          dsimp only [U₀'] at hWdim
          rw [hW_eq, finrank_quotGrEquiv_inf] at hWdim
          dsimp only at hWdim
          have hdim_ge : 1 ≤ Module.finrank Fq ↥(Usub.1.submodule ⊓ U₀.submodule) := by
            have hle := Submodule.finrank_mono (le_inf Usub.2 hℓU₀)
            rwa [ℓ.finrank_submodule] at hle
          have hdim2 : Module.finrank Fq ↥(Usub.1.submodule ⊓ U₀.submodule) = 2 := by omega
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hUne, hUα⟩, hdim2⟩, Usub.2⟩
        · exact (quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm.injective (Subtype.ext h)
        · obtain ⟨hUS₂, hℓU⟩ := Finset.mem_filter.mp hU
          obtain ⟨hUer, hUdim⟩ := Finset.mem_filter.mp hUS₂
          obtain ⟨hUne, hUα⟩ := Finset.mem_erase.mp hUer
          let W := quotGrEquiv (by decide : 1 ≤ 3) ℓ ⟨U, hℓU⟩
          refine ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩, ?_⟩, ?_⟩
          · apply hUne
            exact congrArg Subtype.val ((quotGrEquiv (by decide : 1 ≤ 3) ℓ).injective heq)
          · exact (quotientLink_quotGrEquiv_mem_support_iff (by decide : 1 ≤ 3) α ℓ hℓU).mpr hUα
          · dsimp only [W, U₀']
            rw [finrank_quotGrEquiv_inf, hUdim]
          · exact congrArg Subtype.val
              ((quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm_apply_apply ⟨U, hℓU⟩)
      have hYcard :
          (β.support.filter (fun W ↦ W.submodule ⊓ U₀'.submodule = ⊥)).card =
            (S₁.filter (fun U ↦ U.submodule ⊓ U₀.submodule = ℓ.submodule)).card := by
        refine Finset.card_bij (fun W _ ↦ ((quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm W).1)
          (fun W hW ↦ ?_) (fun W₁ _ W₂ _ h ↦ ?_) (fun U hU ↦ ?_)
        · obtain ⟨hWβ, hWbot⟩ := Finset.mem_filter.mp hW
          let Usub := (quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm W
          have hUα : Usub.1 ∈ α.support := (quotientLink_mem_support_iff (by decide : 1 ≤ 3)
            α ℓ W).mp hWβ
          have hW_eq : W = quotGrEquiv (by decide : 1 ≤ 3) ℓ Usub :=
            ((quotGrEquiv (by decide : 1 ≤ 3) ℓ).apply_symm_apply W).symm
          rw [hW_eq, quotGrEquiv_inf_eq_bot_iff] at hWbot
          have hdim1 : Module.finrank Fq ↥(Usub.1.submodule ⊓ U₀.submodule) = 1 := by
            rw [hWbot, ℓ.finrank_submodule]
          have hUne : Usub.1 ≠ U₀ := fun heq ↦ by
            rw [heq, inf_idem] at hWbot
            have hdim := congrArg (fun S : Submodule Fq V ↦ Module.finrank Fq S) hWbot
            rw [U₀.finrank_submodule, ℓ.finrank_submodule] at hdim
            omega
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hUne, hUα⟩, hdim1⟩, hWbot⟩
        · exact (quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm.injective (Subtype.ext h)
        · obtain ⟨hUS₁, hUinf⟩ := Finset.mem_filter.mp hU
          obtain ⟨hUer, _⟩ := Finset.mem_filter.mp hUS₁
          obtain ⟨_, hUα⟩ := Finset.mem_erase.mp hUer
          have hℓU : ℓ.submodule ≤ U.submodule := hUinf ▸ inf_le_left
          let W := quotGrEquiv (by decide : 1 ≤ 3) ℓ ⟨U, hℓU⟩
          refine ⟨W, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · exact (quotientLink_quotGrEquiv_mem_support_iff (by decide : 1 ≤ 3) α ℓ hℓU).mpr hUα
          · dsimp only [W, U₀']
            rw [quotGrEquiv_inf_eq_bot_iff]
            exact hUinf
          · exact congrArg Subtype.val
              ((quotGrEquiv (by decide : 1 ≤ 3) ℓ).symm_apply_apply ⟨U, hℓU⟩)
      rwa [hXcard, hYcard] at hrel
  have hsum := Finset.sum_le_sum hrel_all
  have hDcard : (subFinset U₀.submodule 1).card = qInt (Nat.card Fq) 3 := by
    rw [card_subFinset, U₀.finrank_submodule, ← qInt_eq_qBinom]
  have hlhs : ∑ _ℓ ∈ subFinset U₀.submodule 1, Nat.card Fq * (Nat.card Fq + 1) =
      (Nat.card Fq + 1) * (Nat.card Fq * qInt (Nat.card Fq) 3) := by
    rw [Finset.sum_const, hDcard, smul_eq_mul]
    ring
  have hsum₂ : ∑ ℓ ∈ subFinset U₀.submodule 1,
      (S₂.filter (fun U ↦ ℓ.submodule ≤ U.submodule)).card = (Nat.card Fq + 1) * S₂.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ U ∈ S₂, ∑ ℓ ∈ subFinset U₀.submodule 1,
        (if ℓ.submodule ≤ U.submodule then 1 else 0) = Nat.card Fq + 1 := fun U hU ↦ by
      rw [← Finset.card_filter]
      have hfilt : (subFinset U₀.submodule 1).filter (fun ℓ ↦ ℓ.submodule ≤ U.submodule) =
          subFinset (U₀.submodule ⊓ U.submodule) 1 := by
        ext ℓ
        simp only [Finset.mem_filter, mem_subFinset, le_inf_iff]
      have hdim2 : Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule) = 2 := by
        rw [inf_comm]
        exact (Finset.mem_filter.mp hU).2
      rw [hfilt, card_subFinset, hdim2, ← qInt_eq_qBinom, qInt_two]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum₁ : ∑ ℓ ∈ subFinset U₀.submodule 1,
      (S₁.filter (fun U ↦ U.submodule ⊓ U₀.submodule = ℓ.submodule)).card = S₁.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ U ∈ S₁, ∑ ℓ ∈ subFinset U₀.submodule 1,
        (if U.submodule ⊓ U₀.submodule = ℓ.submodule then 1 else 0) = 1 := fun U hU ↦ by
      have hdim1 : Module.finrank Fq ↥(U.submodule ⊓ U₀.submodule) = 1 :=
        (Finset.mem_filter.mp hU).2
      let ℓU : Grassmannian Fq 1 V := ⟨U.submodule ⊓ U₀.submodule, inferInstance, hdim1⟩
      have hℓU_in : ℓU ∈ subFinset U₀.submodule 1 := mem_subFinset.mpr inf_le_right
      have hite : ∀ ℓ ∈ subFinset U₀.submodule 1,
          (if U.submodule ⊓ U₀.submodule = ℓ.submodule then 1 else 0) =
            if ℓ = ℓU then 1 else 0 := fun ℓ _ ↦ by
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (Grassmannian.ext h1.symm) h2
        · exact absurd (congrArg Grassmannian.submodule h2.symm) h1
        · rfl
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
      simp [hℓU_in]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hlhs, Finset.sum_add_distrib, ← Finset.mul_sum, hsum₂, hsum₁, ← Nat.mul_add] at hsum
  have hmul : Nat.card Fq * qInt (Nat.card Fq) 3 ≤ S₂.card + S₁.card :=
    Nat.le_of_mul_le_mul_left hsum (Nat.succ_pos _)
  rw [qInt_succ']
  omega

end DegreeThree

end Papers.arxiv_2608_07683

end
