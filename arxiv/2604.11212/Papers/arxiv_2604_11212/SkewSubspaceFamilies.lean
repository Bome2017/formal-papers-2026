module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Skew Subspace Two-Families and Matrix Product Rank-Drop Bounds

This module formalizes the exterior-algebraic subspace two-families bound of Hegedűs and
Frankl (2024, Theorem 1.8) — generalizing Lovász's (1977) skew subspace theorem — together
with its matrix-product rank-drop corollary and iterated $(2^{n+1})^{n-1} = 2^{n^2-1}$ bound
from Section 6 of Béal, Jugé, Gilburg, Mairesse, and Perrin,
*Sofic measures* (`arXiv:2604.11212v2`).

## Main declarations

* `Papers.arxiv_2604_11212.theoremHF`: if $U_0, \dots, U_{m-1}$ and $V_0, \dots, V_{m-1}$ are
  subspaces of an $n$-dimensional vector space $W$ over a field $K$ such that
  $\dim(U_i \cap V_i) \le t$ for all $i$ and $\dim(U_i \cap V_j) > t$ for all $i < j$, then
  $m \le 2^{n - t}$.
* `Papers.arxiv_2604_11212.corollaryNew`: if $S$ is a set of $n \times n$ matrices over a field
  $K$ such that every sufficiently long product of elements of $S$ has rank at most $r - 1$
  ($r \ge 1$), then every product of $2^{n+1}$ elements of $S$, each of rank $r$, has rank at
  most $r - 1$.
* `Papers.arxiv_2604_11212.rank_le_one_of_length_ge`: iterating the rank-drop bound $n - 1$
  times shows that if $S$ is a set of $n \times n$ matrices ($n \ge 1$) admitting some product of
  rank at most $1$, then every product of length $2^{n^2 - 1}$ has rank at most $1$.

## Source correspondence

* `soficMeasures.tex`, Section 6:
  - Theorem 6.1 (`\label{theoremHF}`, lines 1035–1039): `theoremHF`.
  - Corollary 6.3 (`\label{corollaryNew1}`, lines 1058–1072): `corollaryNew`.
  - Iterated rank-drop step in `\begin{proofof}{of the bound $k = 2^{n^2-1}$}` (lines 1074–1078):
    `rank_le_one_of_length_ge`.

## Formalization notes

None in the statements of Theorem 6.1 or Corollary 6.3
(`\label{corollaryNew1}`, formerly `\label{corollaryNew}`, assuming $r \ge 1$). In the proof
sketch of Corollary 6.3 (`soficMeasures.tex`, lines 1064–1067), the paper writes right-acting
conventions `U_i = \ker(M_{i+1})`, `V_i = \Im(M_i)`, and
$M_1 \cdots M_j (M_i \cdots M_j) M_{j+1} \cdots M_k$; for left-acting matrices ($v \mapsto M v$),
$U_i = \mathrm{range}(M_{i+1})$ and $V_i = \ker(M_i)$, and the pumped product for $i < j$ repeats
$M_{i+1} \cdots M_j$.
-/

@[expose] public section

namespace Papers.arxiv_2604_11212

open Module Submodule Finset
open scoped TensorProduct

section ExteriorBaseCase

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- Extending disjoint bases of two subspaces `U` and `V` with `Disjoint U V` to a basis of `W`
indexed by `Fin (Module.finrank K W)`. -/
private lemma exists_basis_of_disjointSubspaces {U V : Submodule K W} (hUV : Disjoint U V) :
    ∃ (s t : Finset (Fin (Module.finrank K W))) (b : Basis (Fin (Module.finrank K W)) K W),
      (∀ x ∈ U, ∃ c : Fin (Module.finrank K W) → K, x = ∑ i ∈ s, c i • b i) ∧
      (∀ y ∈ V, ∃ d : Fin (Module.finrank K W) → K, y = ∑ j ∈ t, d j • b j) ∧
      Disjoint s t := by
  classical
  let bU := Module.finBasis K U
  let bV := Module.finBasis K V
  let dU := Module.finrank K U
  let dV := Module.finrank K V
  let v0 : Fin dU ⊕ Fin dV → W := Sum.elim (fun i ↦ (bU i : W)) (fun j ↦ (bV j : W))
  have hli : LinearIndependent K v0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hu_mem : (∑ i : Fin dU, g (Sum.inl i) • (bU i : W)) ∈ U :=
      sum_mem fun i _ ↦ U.smul_mem _ (bU i).2
    have hv_mem : (∑ j : Fin dV, g (Sum.inr j) • (bV j : W)) ∈ V :=
      sum_mem fun j _ ↦ V.smul_mem _ (bV j).2
    have hsum_eq : (∑ i : Fin dU, g (Sum.inl i) • (bU i : W)) =
        -(∑ j : Fin dV, g (Sum.inr j) • (bV j : W)) := eq_neg_of_add_eq_zero_left hg
    have hu_zero : (∑ i : Fin dU, g (Sum.inl i) • (bU i : W)) = 0 := by
      have hmemV : (∑ i : Fin dU, g (Sum.inl i) • (bU i : W)) ∈ V := hsum_eq ▸ V.neg_mem hv_mem
      exact (disjoint_def.mp hUV) _ hu_mem hmemV
    have hv_zero : (∑ j : Fin dV, g (Sum.inr j) • (bV j : W)) = 0 := by
      rw [hu_zero, zero_eq_neg] at hsum_eq
      exact hsum_eq
    have hu_coe : (∑ i : Fin dU, g (Sum.inl i) • bU i) = 0 :=
      Subtype.ext (by simpa using hu_zero)
    have hv_coe : (∑ j : Fin dV, g (Sum.inr j) • bV j) = 0 :=
      Subtype.ext (by simpa using hv_zero)
    intro x
    rcases x with i | j
    · exact Fintype.linearIndependent_iff.mp bU.linearIndependent _ hu_coe i
    · exact Fintype.linearIndependent_iff.mp bV.linearIndependent _ hv_coe j
  have hs_id : LinearIndepOn K id (Set.range v0) := hli.linearIndepOn_id
  let sExt := hs_id.extend (Set.subset_univ _)
  let b : Basis sExt K W := Module.Basis.extend hs_id
  let : Fintype sExt := Set.Finite.fintype (Set.toFinite _)
  have hcard : Fintype.card sExt = Module.finrank K W :=
    (Module.finrank_eq_card_basis b).symm
  let e : sExt ≃ Fin (Module.finrank K W) :=
    (Fintype.equivFin sExt).trans (finCongr hcard)
  let bFin : Basis (Fin (Module.finrank K W)) K W := b.reindex e
  let idxU : Fin dU → Fin (Module.finrank K W) :=
    fun i ↦ e ⟨(bU i : W), hs_id.subset_extend _ (Set.mem_range_self (Sum.inl i))⟩
  let idxV : Fin dV → Fin (Module.finrank K W) :=
    fun j ↦ e ⟨(bV j : W), hs_id.subset_extend _ (Set.mem_range_self (Sum.inr j))⟩
  let s : Finset (Fin (Module.finrank K W)) := Finset.univ.image idxU
  let t : Finset (Fin (Module.finrank K W)) := Finset.univ.image idxV
  refine ⟨s, t, bFin, ?_, ?_, ?_⟩
  · intro x hx
    have hx_eq : x = ∑ i : Fin dU, bU.repr ⟨x, hx⟩ i • (bU i : W) := by
      simp only [← Submodule.coe_sum, ← Submodule.coe_smul, Basis.sum_repr]
    have hidxU_inj : Function.Injective idxU := fun i₁ i₂ h ↦
      bU.injective (Subtype.ext (Subtype.mk.inj (e.injective h)))
    refine ⟨fun k ↦ if hk : ∃ i : Fin dU, idxU i = k then
        bU.repr ⟨x, hx⟩ (Classical.choose hk) else 0, ?_⟩
    conv_lhs => rw [hx_eq]
    rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hidxU_inj h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hex : ∃ i' : Fin dU, idxU i' = idxU i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hidxU_inj (Classical.choose_spec hex)
    simp only [dite_eq_left hex, hch, bFin, Basis.reindex_apply, idxU, e.symm_apply_apply]
    dsimp only [b]
    rw [Module.Basis.coe_extend]
  · intro y hy
    have hy_eq : y = ∑ j : Fin dV, bV.repr ⟨y, hy⟩ j • (bV j : W) := by
      simp only [← Submodule.coe_sum, ← Submodule.coe_smul, Basis.sum_repr]
    have hidxV_inj : Function.Injective idxV := fun j₁ j₂ h ↦
      bV.injective (Subtype.ext (Subtype.mk.inj (e.injective h)))
    refine ⟨fun k ↦ if hk : ∃ j : Fin dV, idxV j = k then
        bV.repr ⟨y, hy⟩ (Classical.choose hk) else 0, ?_⟩
    conv_lhs => rw [hy_eq]
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hidxV_inj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hex : ∃ j' : Fin dV, idxV j' = idxV j := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := hidxV_inj (Classical.choose_spec hex)
    simp only [dite_eq_left hex, hch, bFin, Basis.reindex_apply, idxV, e.symm_apply_apply]
    dsimp only [b]
    rw [Module.Basis.coe_extend]
  · rw [Finset.disjoint_left]
    intro k hks hkt
    rcases Finset.mem_image.mp hks with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hkt with ⟨j, _, h⟩
    have heq : (bU i : W) = (bV j : W) := Subtype.mk.inj (e.injective h.symm)
    have hmemU : (bU i : W) ∈ U := (bU i).2
    have hmemV : (bU i : W) ∈ V := heq ▸ (bV j).2
    have h0 : (bU i : W) = 0 := (disjoint_def.mp hUV) _ hmemU hmemV
    exact bU.ne_zero i (Subtype.ext h0)

omit [Module.Finite K W] in
/-- Evaluating `b.ExteriorAlgebra` on a singleton `{a}` yields `ExteriorAlgebra.ι K (b a)`. -/
private lemma exteriorBasis_singleton {I : Type*} [LinearOrder I] (b : Basis I K W) (a : I) :
    b.ExteriorAlgebra ({a} : Finset I) = ExteriorAlgebra.ι K (b a) := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_singleton a)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Function.comp_apply]
  congr 2
  have hmem : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton a)) ⟨0, Nat.zero_lt_one⟩ ∈
      ({a} : Finset I) := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact Finset.orderEmbOfFin_mem ({a} : Finset I) (Finset.card_singleton a) ⟨0, Nat.zero_lt_one⟩
  exact Finset.mem_singleton.mp hmem

omit [Module.Finite K W] in
/-- Right-multiplying `b.ExteriorAlgebra s` by `ExteriorAlgebra.ι K (b a)` vanishes when `a ∈ s`. -/
private lemma exteriorBasis_mul_ι_eq_zero {I : Type*} [LinearOrder I] (b : Basis I K W)
    {s : Finset I} {a : I} (ha : a ∈ s) :
    b.ExteriorAlgebra s * ExteriorAlgebra.ι K (b a) = 0 := by
  classical
  rw [← exteriorBasis_singleton b a]
  have hnotdisj : ¬ Disjoint s ({a} : Finset I) := by
    rw [Finset.not_disjoint_iff]
    exact ⟨a, ha, Finset.mem_singleton_self a⟩
  let sp : Set.powersetCard I #s := ⟨s, rfl⟩
  let ap : Set.powersetCard I #({a} : Finset I) := ⟨{a}, rfl⟩
  exact ExteriorAlgebra.basis_mul_of_not_disjoint b sp ap hnotdisj

omit [Module.Finite K W] in
/-- Left-multiplying `b.ExteriorAlgebra t` by `ExteriorAlgebra.ι K (b a)` vanishes when `a ∈ t`. -/
private lemma ι_mul_exteriorBasis_eq_zero {I : Type*} [LinearOrder I] (b : Basis I K W)
    {t : Finset I} {a : I} (ha : a ∈ t) :
    ExteriorAlgebra.ι K (b a) * b.ExteriorAlgebra t = 0 := by
  classical
  rw [← exteriorBasis_singleton b a]
  have hnotdisj : ¬ Disjoint ({a} : Finset I) t := by
    rw [Finset.not_disjoint_iff]
    exact ⟨a, Finset.mem_singleton_self a, ha⟩
  let ap : Set.powersetCard I #({a} : Finset I) := ⟨{a}, rfl⟩
  let tp : Set.powersetCard I #t := ⟨t, rfl⟩
  exact ExteriorAlgebra.basis_mul_of_not_disjoint b ap tp hnotdisj

/-- Base case `t = 0` of the Hegedűs–Frankl / Lovász skew subspace two-families bound over any
field `K`. -/
private theorem theoremHF_zero {m : ℕ} (U V : Fin m → Submodule K W)
    (h0 : ∀ i, U i ⊓ V i = ⊥) (hpos : ∀ {i j : Fin m}, i < j → 0 < Module.finrank K ↥(U i ⊓ V j)) :
    m ≤ 2 ^ Module.finrank K W := by
  classical
  have hdata : ∀ i : Fin m, ∃ (ω η : ExteriorAlgebra K W),
      ω * η ≠ 0 ∧
      (∀ w ∈ U i, w ≠ 0 → ∃ ω' : ExteriorAlgebra K W, ω = ω' * ExteriorAlgebra.ι K w) ∧
      (∀ w ∈ V i, ExteriorAlgebra.ι K w * η = 0) := by
    intro i
    obtain ⟨s, t, b, hU, hV, hdisj⟩ :=
      exists_basis_of_disjointSubspaces (disjoint_iff.mpr (h0 i))
    refine ⟨b.ExteriorAlgebra s, b.ExteriorAlgebra t, ?_, ?_, ?_⟩
    · let sp : Set.powersetCard (Fin (Module.finrank K W)) #s := ⟨s, rfl⟩
      let tp : Set.powersetCard (Fin (Module.finrank K W)) #t := ⟨t, rfl⟩
      have hdisj_st : Disjoint sp.val tp.val := hdisj
      have hmul := ExteriorAlgebra.basis_mul_of_disjoint b sp tp hdisj_st
      change b.ExteriorAlgebra sp * b.ExteriorAlgebra tp ≠ 0
      rw [hmul]
      intro hzero
      have hcoord := congrArg
        (fun x ↦ b.ExteriorAlgebra.repr x (Set.powersetCard.disjUnion hdisj_st).1) hzero
      rw [Units.smul_def, map_zsmul, Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_same, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        ← Units.smul_def] at hcoord
      let u0 := (Set.powersetCard.permOfDisjoint hdisj_st).sign
      have h1 := congrArg (u0 • ·) hcoord
      simp only [u0, smul_zero, ← smul_assoc, smul_eq_mul, Int.units_mul_self, one_smul] at h1
      exact one_ne_zero h1
    · intro w hwU hw0
      obtain ⟨c, hcw⟩ := hU w hwU
      have hex : ∃ a₀ ∈ s, c a₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hw0
        rw [hcw]
        exact Finset.sum_eq_zero fun a ha ↦ by rw [hall a ha, zero_smul]
      obtain ⟨a₀, ha₀s, hca₀⟩ := hex
      let s' := s.erase a₀
      have hdisj' : Disjoint s' ({a₀} : Finset (Fin (Module.finrank K W))) :=
        Finset.disjoint_erase_comm.mpr (by simp)
      let sp' : Set.powersetCard (Fin (Module.finrank K W)) #s' := ⟨s', rfl⟩
      let ap :
          Set.powersetCard (Fin (Module.finrank K W)) #({a₀} : Finset (Fin (Module.finrank K W))) :=
        ⟨{a₀}, rfl⟩
      have hdisj'_st : Disjoint sp'.val ap.val := hdisj'
      have hmul' := ExteriorAlgebra.basis_mul_of_disjoint b sp' ap hdisj'_st
      have hunion : (Set.powersetCard.disjUnion hdisj'_st).1 = s := by
        ext x
        simp only [Set.powersetCard.disjUnion, Finset.mem_disjUnion, Finset.mem_erase,
          Finset.mem_singleton, s', sp', ap]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2 ▸ ha₀s), fun h ↦ ?_⟩
        by_cases hxa : x = a₀
        · exact Or.inr hxa
        · exact Or.inl ⟨hxa, h⟩
      let u := (Set.powersetCard.permOfDisjoint hdisj'_st).sign
      have hdecomp : b.ExteriorAlgebra s =
          u • (b.ExteriorAlgebra s' * ExteriorAlgebra.ι K (b a₀)) := by
        have hmul'' : b.ExteriorAlgebra s' * ExteriorAlgebra.ι K (b a₀) =
            u • b.ExteriorAlgebra s := by
          rw [← exteriorBasis_singleton b a₀]
          change b.ExteriorAlgebra sp' * b.ExteriorAlgebra ap = _
          rw [hmul', hunion]
        rw [hmul'', smul_smul, Int.units_mul_self, one_smul]
      have hba₀ : b a₀ = (c a₀)⁻¹ • (w - ∑ a ∈ s', c a • b a) := by
        have hsplit : w = c a₀ • b a₀ + ∑ a ∈ s', c a • b a := by
          rw [hcw, ← Finset.add_sum_erase s (fun a ↦ c a • b a) ha₀s]
        rw [hsplit, add_sub_cancel_right, inv_smul_smul₀ hca₀]
      have hι_ba₀ : ExteriorAlgebra.ι K (b a₀) =
          (c a₀)⁻¹ • (ExteriorAlgebra.ι K w - ∑ a ∈ s', c a • ExteriorAlgebra.ι K (b a)) := by
        rw [hba₀, map_smul, map_sub, map_sum]
        simp only [map_smul]
      have hkill : b.ExteriorAlgebra s' * ∑ a ∈ s', c a • ExteriorAlgebra.ι K (b a) = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        rw [Algebra.mul_smul_comm, exteriorBasis_mul_ι_eq_zero b ha, smul_zero]
      refine ⟨(c a₀)⁻¹ • (u • b.ExteriorAlgebra s'), ?_⟩
      rw [hdecomp, hι_ba₀, Algebra.mul_smul_comm, mul_sub, hkill, sub_zero, smul_comm,
        Algebra.smul_mul_assoc]
      exact congrArg (HSMul.hSMul (c a₀)⁻¹)
        (smul_mul_assoc u (b.ExteriorAlgebra s') (ExteriorAlgebra.ι K w)).symm
    · intro w hwV
      obtain ⟨d, hdw⟩ := hV w hwV
      rw [hdw, map_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun b₀ hb₀ ↦ ?_
      rw [map_smul, Algebra.smul_mul_assoc, ι_mul_exteriorBasis_eq_zero b hb₀, smul_zero]
  choose ω η hdiag hleft hright using hdata
  have hcross : ∀ {i j : Fin m}, i < j → ω i * η j = 0 := by
    intro i j hij
    have hdim : 0 < Module.finrank K ↥(U i ⊓ V j) := hpos hij
    have hnt : Nontrivial ↥(U i ⊓ V j) := Module.finrank_pos_iff.mp hdim
    obtain ⟨w, hw0⟩ := exists_ne (0 : ↥(U i ⊓ V j))
    have hw_ne : (w : W) ≠ 0 := Subtype.coe_ne_coe.mpr hw0
    obtain ⟨ω', hω'⟩ := hleft i w.1 w.2.1 hw_ne
    rw [hω', mul_assoc, hright j w.1 w.2.2, mul_zero]
  have hli : LinearIndependent K ω := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j₀ := S.max' hSne
    have hj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hmul0 := congrArg (· * η j₀) hc
    simp only [zero_mul, Finset.sum_mul, Algebra.smul_mul_assoc] at hmul0
    have hsum_eq : (∑ i : Fin m, c i • (ω i * η j₀)) = c j₀ • (ω j₀ * η j₀) := by
      refine Finset.sum_eq_single j₀ ?_ (fun h ↦ absurd (Finset.mem_univ j₀) h)
      intro i _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hcross hlt, smul_zero]
      · have hi_not_S : i ∉ S := fun hiS ↦ not_lt_of_ge (Finset.le_max' S i hiS) hgt
        have hci : c i = 0 := by
          by_contra hci'
          exact hi_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci'⟩)
        rw [hci, zero_smul]
    rw [hsum_eq, smul_eq_zero] at hmul0
    exact hmul0.elim hj₀ (hdiag j₀)
  let bW := Module.finBasis K W
  let : Module.Finite K (ExteriorAlgebra K W) := Module.Finite.of_basis bW.ExteriorAlgebra
  have hcard : m ≤ Module.finrank K (ExteriorAlgebra K W) := by
    simpa using hli.fintype_card_le_finrank
  have hdim_ext : Module.finrank K (ExteriorAlgebra K W) = 2 ^ Module.finrank K W := by
    rw [Module.finrank_eq_card_basis bW.ExteriorAlgebra]
    simp [Fintype.card_finset]
  omega

end ExteriorBaseCase

section InfiniteHyperplaneSlice

variable {K W : Type*} [Field K] [Infinite K] [AddCommGroup W] [Module K W] [Module.Finite K W]

omit [Module.Finite K W] in
/-- Over an infinite field `K`, a finite collection of proper submodules of `W` cannot cover `W`. -/
private lemma exists_notMem_finset_submodules {ι : Type*} (S : Finset ι)
    (M : ι → Submodule K W) (hM : ∀ i ∈ S, M i ≠ ⊤) :
    ∃ x : W, ∀ i ∈ S, x ∉ M i := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)
    by_cases hxa : x ∈ M a
    · have ha_ne : M a ≠ ⊤ := hM a (Finset.mem_insert_self a S)
      obtain ⟨y, hy⟩ : ∃ y : W, y ∉ M a := by
        by_contra hall
        push Not at hall
        exact ha_ne (eq_top_iff.mpr fun z _ ↦ hall z)
      let bad : Finset K := insert 0 (S.biUnion fun i ↦
        if h : ∃ c : K, x + c • y ∈ M i then {Classical.choose h} else ∅)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      have hc_ne0 : c ≠ 0 := fun h0 ↦ hc (h0 ▸ Finset.mem_insert_self 0 _)
      refine ⟨x + c • y, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · intro hmem
        have hcy : c • y ∈ M i := by
          simpa using (M i).sub_mem hmem hxa
        exact hy ((M i).smul_mem_iff hc_ne0 |>.mp hcy)
      · intro hmem
        have hex : ∃ c' : K, x + c' • y ∈ M i := ⟨c, hmem⟩
        let c' := Classical.choose hex
        have hc' : x + c' • y ∈ M i := Classical.choose_spec hex
        have hcc' : c = c' := by
          by_contra hne
          have hdiff : (c - c') • y ∈ M i := by
            have hsub := (M i).sub_mem hmem hc'
            simpa [sub_smul, add_sub_add_left_eq_sub] using hsub
          have hyi : y ∈ M i := ((M i).smul_mem_iff (sub_ne_zero.mpr hne)).mp hdiff
          have hxi : x ∈ M i := by
            have hsub := (M i).sub_mem hmem ((M i).smul_mem c hyi)
            simpa using hsub
          exact hx i hiS hxi
        apply hc
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hiS, ?_⟩)
        simp only [dite_eq_left hex, Finset.mem_singleton, hcc', c']
    · refine ⟨x, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact hxa
      · exact hx i hiS

omit [Infinite K] in
/-- Hyperplane intersection decreases dimension by `1` whenever a subspace is not contained in the
hyperplane. -/
private lemma finrank_inf_ker_eq_pred {Z : Submodule K W} {α : Module.Dual K W}
    (hZ : ∃ z ∈ Z, α z ≠ 0) :
    Module.finrank K ↥(Z ⊓ LinearMap.ker α) + 1 = Module.finrank K Z := by
  let f : Z →ₗ[K] K := α.comp Z.subtype
  have hker : LinearMap.ker f = (Z ⊓ LinearMap.ker α).comap Z.subtype := by
    ext z
    simp [f]
  have hker_dim : Module.finrank K (LinearMap.ker f) =
      Module.finrank K ↥(Z ⊓ LinearMap.ker α) := by
    rw [hker]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)
  obtain ⟨z, hzZ, hαz⟩ := hZ
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r * (α z)⁻¹) • ⟨z, hzZ⟩, ?_⟩
    simp [f, mul_assoc, inv_mul_cancel₀ hαz]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, hker_dim, add_comm] at hrn
  exact hrn

omit [Infinite K] in
/-- Hyperplane intersection decreases dimension by at most `1` for every subspace. -/
private lemma finrank_le_finrank_inf_ker_add_one (Z : Submodule K W) (α : Module.Dual K W) :
    Module.finrank K Z ≤ Module.finrank K ↥(Z ⊓ LinearMap.ker α) + 1 := by
  by_cases hZ : ∃ z ∈ Z, α z ≠ 0
  · exact (finrank_inf_ker_eq_pred hZ).ge
  · push Not at hZ
    have hle : Z ≤ LinearMap.ker α := fun z hz ↦ hZ z hz
    have hinf : Z ⊓ LinearMap.ker α = Z := inf_eq_left.mpr hle
    rw [hinf]
    omega

/-- Hegedűs–Frankl / Lovász skew subspace bound over an infinite field `K`. -/
private theorem theoremHF_infinite {t m : ℕ} (U V : Fin m → Submodule K W)
    (hdiag : ∀ i, Module.finrank K ↥(U i ⊓ V i) ≤ t)
    (hoff : ∀ {i j : Fin m}, i < j → t < Module.finrank K ↥(U i ⊓ V j)) :
    m ≤ 2 ^ (Module.finrank K W - t) := by
  induction t generalizing W with
  | zero =>
    refine theoremHF_zero U V ?_ hoff
    intro i
    have h0 := hdiag i
    rw [Nat.le_zero, Submodule.finrank_eq_zero] at h0
    exact h0
  | succ s ih =>
    by_cases hm : m ≤ 1
    · exact hm.trans Nat.one_le_two_pow
    · push Not at hm
      have h01 : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := by simp
      have hdim01 : s + 1 < Module.finrank K ↥(U ⟨0, by omega⟩ ⊓ V ⟨1, by omega⟩) := hoff h01
      have hle_top : Module.finrank K ↥(U ⟨0, by omega⟩ ⊓ V ⟨1, by omega⟩) ≤ Module.finrank K W :=
        Submodule.finrank_le _
      have hdimW : s + 2 ≤ Module.finrank K W :=
        Nat.succ_le_of_lt (lt_of_lt_of_le hdim01 hle_top)
      have hW_pos : 0 < Module.finrank K W := by
        clear * - hdimW
        omega
      have hW_nt : Nontrivial W := (Module.finrank_pos_iff (R := K)).mp hW_pos
      have hex_dual : ∀ w : W, w ≠ 0 → ∃ α : Module.Dual K W, α w ≠ 0 := by
        intro w hw
        obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span K ({w} : Set W))
        let f : Submodule.span K ({w} : Set W) →ₗ[K] K :=
          (LinearEquiv.coord K W w hw).toLinearMap
        refine ⟨f.comp (Submodule.projectionOnto _ Q hQ), ?_⟩
        have hw_mem : w ∈ Submodule.span K ({w} : Set W) :=
          Submodule.subset_span (Set.mem_singleton w)
        have hproj : Submodule.projectionOnto _ Q hQ w = ⟨w, hw_mem⟩ :=
          Submodule.projectionOnto_apply_left hQ ⟨w, hw_mem⟩
        simp [f, hproj, LinearEquiv.coord_self]
      let S : Finset (Option (Fin m)) :=
        insert none ((Finset.univ.filter fun i ↦ Module.finrank K ↥(U i ⊓ V i) = s + 1).image some)
      let ann : Option (Fin m) → Submodule K (Module.Dual K W) := fun
        | none => ⊥
        | some i =>
          { carrier := {α | ∀ z ∈ U i ⊓ V i, α z = 0}
            add_mem' := fun h₁ h₂ z hz ↦ by simp [h₁ z hz, h₂ z hz]
            zero_mem' := fun _ _ ↦ rfl
            smul_mem' := fun c _ h z hz ↦ by simp [h z hz] }
      have hann_proper : ∀ x ∈ S, ann x ≠ ⊤ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_some
        · intro htop
          obtain ⟨w, hw0⟩ := exists_ne (0 : W)
          obtain ⟨β, hβw⟩ := hex_dual w hw0
          have hmem : β ∈ (⊥ : Submodule K (Module.Dual K W)) := by
            change β ∈ ann none
            rw [htop]
            exact Submodule.mem_top
          rw [Submodule.mem_bot] at hmem
          exact hβw (by simp [hmem])
        · rcases Finset.mem_image.mp hx_some with ⟨i, hi_filt, rfl⟩
          have hdim_i : Module.finrank K ↥(U i ⊓ V i) = s + 1 := (Finset.mem_filter.mp hi_filt).2
          have hpos_i : 0 < Module.finrank K ↥(U i ⊓ V i) := by
            clear * - hdim_i
            omega
          have hnt_i : Nontrivial ↥(U i ⊓ V i) := (Module.finrank_pos_iff (R := K)).mp hpos_i
          obtain ⟨z, hz0⟩ := exists_ne (0 : ↥(U i ⊓ V i))
          have hz_ne : (z : W) ≠ 0 := Subtype.coe_ne_coe.mpr hz0
          obtain ⟨α, hαz⟩ := hex_dual z.1 hz_ne
          intro htop
          have hmem : α ∈ ann (some i) := by
            rw [htop]
            exact Submodule.mem_top
          exact hαz (hmem z.1 z.2)
      obtain ⟨α, hα⟩ := exists_notMem_finset_submodules S ann hann_proper
      have hα_ne : α ≠ 0 := by
        have hnone := hα none (Finset.mem_insert_self none _)
        simpa [ann] using hnone
      let H : Submodule K W := LinearMap.ker α
      have hH_dim : Module.finrank K H + 1 = Module.finrank K W := by
        have hex : ∃ z ∈ (⊤ : Submodule K W), α z ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hα_ne
          ext x
          exact hall x Submodule.mem_top
        have htop_pred := finrank_inf_ker_eq_pred hex
        rw [top_inf_eq, finrank_top] at htop_pred
        exact htop_pred
      let U' : Fin m → Submodule K H := fun i ↦ (U i ⊓ H).comap H.subtype
      let V' : Fin m → Submodule K H := fun i ↦ (V i ⊓ H).comap H.subtype
      have hdim_inf' : ∀ A B : Submodule K W,
          Module.finrank K ↥((A ⊓ H).comap H.subtype ⊓ (B ⊓ H).comap H.subtype) =
            Module.finrank K ↥((A ⊓ B) ⊓ H) := by
        intro A B
        have heq : (A ⊓ H).comap H.subtype ⊓ (B ⊓ H).comap H.subtype =
            ((A ⊓ B) ⊓ H).comap H.subtype := by
          ext x
          simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype]
          tauto
        rw [heq]
        exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_right)
      have hdiag' : ∀ i, Module.finrank K ↥(U' i ⊓ V' i) ≤ s := by
        intro i
        rw [hdim_inf']
        have hi_le : Module.finrank K ↥(U i ⊓ V i) ≤ s + 1 := hdiag i
        rcases lt_or_eq_of_le hi_le with hlt | heq
        · exact le_trans (Submodule.finrank_mono inf_le_left) (Nat.lt_succ_iff.mp hlt)
        · have hiS : some i ∈ S := Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩, rfl⟩)
          have hnot : α ∉ ann (some i) := hα (some i) hiS
          have hex : ∃ z ∈ U i ⊓ V i, α z ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hnot hall
          have hpred : Module.finrank K ↥((U i ⊓ V i) ⊓ H) + 1 =
              Module.finrank K ↥(U i ⊓ V i) := finrank_inf_ker_eq_pred hex
          clear * - hpred heq
          omega
      have hoff' : ∀ {i j : Fin m}, i < j → s < Module.finrank K ↥(U' i ⊓ V' j) := by
        intro i j hij
        rw [hdim_inf']
        have hstep : Module.finrank K ↥(U i ⊓ V j) ≤
            Module.finrank K ↥((U i ⊓ V j) ⊓ H) + 1 :=
          finrank_le_finrank_inf_ker_add_one (U i ⊓ V j) α
        have hij' : s + 1 < Module.finrank K ↥(U i ⊓ V j) := hoff hij
        clear * - hstep hij'
        omega
      have hrec := @ih H _ _ _ U' V' hdiag' hoff'
      have hexp : Module.finrank K H - s = Module.finrank K W - (s + 1) := by
        clear * - hH_dim
        omega
      rwa [hexp] at hrec

end InfiniteHyperplaneSlice

section GeneralField

/-- **Theorem 6.1 (`\label{theoremHF}`, lines 1035–1039)**: Hegedűs–Frankl (2024, Theorem 1.8) /
Lovász (1977) skew subspace two-families bound.
If `U_0, ..., U_{m-1}` and `V_0, ..., V_{m-1}` are subspaces of an `n`-dimensional vector space `W`
over an arbitrary field `K` such that `dim(U_i ∩ V_i) ≤ t` for all `i` and
`dim(U_i ∩ V_j) > t` for all `i < j`, then `m ≤ 2^{n - t}`. -/
theorem theoremHF {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {t m : ℕ} (U V : Fin m → Submodule K W)
    (hdiag : ∀ i, Module.finrank K ↥(U i ⊓ V i) ≤ t)
    (hoff : ∀ {i j : Fin m}, i < j → t < Module.finrank K ↥(U i ⊓ V j)) :
    m ≤ 2 ^ (Module.finrank K W - t) := by
  let L := RatFunc K
  let WL := L ⊗[K] W
  have hL_inf : Infinite L :=
    Infinite.of_injective (fun k : ℕ ↦ (RatFunc.X : L) ^ k) fun a b hab ↦ by
      have hinj : Function.Injective (algebraMap (Polynomial K) L) :=
        IsFractionRing.injective (Polynomial K) L
      have hab' : algebraMap (Polynomial K) L (Polynomial.X ^ a) =
          algebraMap (Polynomial K) L (Polynomial.X ^ b) := by
        rw [map_pow, RatFunc.algebraMap_X, map_pow, RatFunc.algebraMap_X]
        exact hab
      have hdeg := congrArg Polynomial.natDegree (hinj hab')
      simpa using hdeg
  have hfinrank_bc :
      ∀ Z : Submodule K W, Module.finrank L (Z.baseChange L) = Module.finrank K Z := by
    intro Z
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl Z
    let p : W →ₗ[K] Z := Submodule.projectionOnto Z Q hQ
    have hp_left : Function.LeftInverse (p.baseChange L) (Z.subtype.baseChange L) := by
      intro x
      change ((p.baseChange L).comp (Z.subtype.baseChange L)) x = x
      rw [← LinearMap.baseChange_comp]
      have hid : p.comp Z.subtype = LinearMap.id :=
        LinearMap.ext fun z ↦ Submodule.projectionOnto_apply_left hQ z
      rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]
    have hinj : Function.Injective (Z.subtype.baseChange L) := hp_left.injective
    have hrng : LinearMap.range (Z.subtype.baseChange L) = Z.baseChange L := rfl
    rw [← hrng, ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj),
      Module.finrank_baseChange]
  have hfinrank_inf_bc : ∀ A B : Submodule K W,
      Module.finrank L ↥(A.baseChange L ⊓ B.baseChange L) = Module.finrank K ↥(A ⊓ B) := by
    intro A B
    have hgrL := Submodule.finrank_sup_add_finrank_inf_eq (A.baseChange L) (B.baseChange L)
    have hgrK := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [← Submodule.baseChange_sup, hfinrank_bc (A ⊔ B), hfinrank_bc A, hfinrank_bc B] at hgrL
    exact Nat.add_left_cancel (hgrL.trans hgrK.symm)
  have hinf := theoremHF_infinite (fun i ↦ (U i).baseChange L) (fun i ↦ (V i).baseChange L)
    (fun i ↦ by rw [hfinrank_inf_bc]; exact hdiag i)
    (fun hij ↦ by rw [hfinrank_inf_bc]; exact hoff hij)
  simpa [WL, Module.finrank_baseChange] using hinf

end GeneralField

section MatrixRankDrop

variable {K : Type*} [Field K]

/-- Partition a list into `k` contiguous blocks of length `B`. -/
private def chunkListN {α : Type*} (B : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | k + 1, xs => xs.take B :: chunkListN B k (xs.drop B)

private lemma length_chunkListN {α : Type*} (B k : ℕ) (xs : List α) :
    (chunkListN B k xs).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => simp [chunkListN, ih]

private lemma flatten_chunkListN {α : Type*} (B k : ℕ) (xs : List α) (h : xs.length = k * B) :
    (chunkListN B k xs).flatten = xs := by
  induction k generalizing xs with
  | zero =>
    simp only [zero_mul, List.length_eq_zero_iff] at h
    subst h
    rfl
  | succ k ih =>
    simp only [chunkListN, List.flatten_cons]
    have hdrop : (xs.drop B).length = k * B := by
      simp only [List.length_drop, h, Nat.succ_mul]
      omega
    rw [ih (xs.drop B) hdrop, List.take_append_drop]

private lemma mem_chunkListN_spec {α : Type*} (B k : ℕ) (xs : List α) (h : xs.length = k * B)
    {b : List α} (hb : b ∈ chunkListN B k xs) :
    b.length = B ∧ ∀ x ∈ b, x ∈ xs := by
  induction k generalizing xs with
  | zero => simp [chunkListN] at hb
  | succ k ih =>
    simp only [chunkListN, List.mem_cons] at hb
    rcases hb with rfl | hb
    · refine ⟨List.length_take_of_le ?_, fun x hx ↦ List.mem_of_mem_take hx⟩
      have : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos k)
      omega
    · have hdrop : (xs.drop B).length = k * B := by
        simp only [List.length_drop, h, Nat.succ_mul]
        omega
      obtain ⟨hlen, hmem⟩ := ih (xs.drop B) hdrop hb
      exact ⟨hlen, fun x hx ↦ List.mem_of_mem_drop (hmem x hx)⟩

private lemma prod_map_prod_chunkListN {n : ℕ} (B k : ℕ) (xs : List (Matrix (Fin n) (Fin n) K))
    (h : xs.length = k * B) :
    ((chunkListN B k xs).map List.prod).prod = xs.prod := by
  induction k generalizing xs with
  | zero =>
    simp only [zero_mul, List.length_eq_zero_iff] at h
    subst h
    rfl
  | succ k ih =>
    simp only [chunkListN, List.map_cons, List.prod_cons]
    have hdrop : (xs.drop B).length = k * B := by
      simp only [List.length_drop, h, Nat.succ_mul]
      omega
    rw [ih (xs.drop B) hdrop, ← List.prod_append, List.take_append_drop]

/-- Concatenating two matrix lists `X` and `Y` of rank `r` preserves rank `r`, `range(X)`, and
`ker(Y)` whenever `ker(X) ∩ range(Y) = ⊥`. -/
private lemma rank_append_eq_of_disjoint_ker_range {n r : ℕ}
    (X Y : List (Matrix (Fin n) (Fin n) K))
    (hX_rk : X.prod.rank = r) (hY_rk : Y.prod.rank = r)
    (hdisj : LinearMap.ker X.prod.mulVecLin ⊓ LinearMap.range Y.prod.mulVecLin = ⊥) :
    (X ++ Y).prod.rank = r ∧
      LinearMap.range (X ++ Y).prod.mulVecLin = LinearMap.range X.prod.mulVecLin ∧
      LinearMap.ker (X ++ Y).prod.mulVecLin = LinearMap.ker Y.prod.mulVecLin := by
  have hcomp : (X ++ Y).prod.mulVecLin = X.prod.mulVecLin.comp Y.prod.mulVecLin := by
    rw [List.prod_append, Matrix.mulVecLin_mul]
  have hker : LinearMap.ker (X ++ Y).prod.mulVecLin = LinearMap.ker Y.prod.mulVecLin := by
    rw [hcomp]
    refine le_antisymm (fun x hx ↦ ?_) (LinearMap.ker_le_ker_comp Y.prod.mulVecLin X.prod.mulVecLin)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hx
    have hbot : Y.prod.mulVecLin x ∈
        LinearMap.ker X.prod.mulVecLin ⊓ LinearMap.range Y.prod.mulVecLin :=
      ⟨hx, LinearMap.mem_range_self _ x⟩
    rw [hdisj, Submodule.mem_bot] at hbot
    exact hbot
  have hrk : (X ++ Y).prod.rank = r := by
    have hrn1 := LinearMap.finrank_range_add_finrank_ker (X ++ Y).prod.mulVecLin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker Y.prod.mulVecLin
    rw [hker] at hrn1
    have hrg_eq : Module.finrank K (LinearMap.range (X ++ Y).prod.mulVecLin) =
        Module.finrank K (LinearMap.range Y.prod.mulVecLin) :=
      Nat.add_right_cancel (hrn1.trans hrn2.symm)
    rw [Matrix.rank, hrg_eq, ← Matrix.rank]
    exact hY_rk
  have hrange : LinearMap.range (X ++ Y).prod.mulVecLin = LinearMap.range X.prod.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [hcomp]
      exact LinearMap.range_comp_le_range Y.prod.mulVecLin X.prod.mulVecLin
    · simpa [Matrix.rank] using hrk.trans hX_rk.symm
  exact ⟨hrk, hrange, hker⟩

/-- **Corollary 6.3 (`\label{corollaryNew1}`, lines 1058–1072)**: If `S` is a set of `n × n`
matrices over a field `K` such that every sufficiently long product of elements of `S` has rank at
most `r - 1` (`r ≥ 1`), then every product `w` of `2 ^ (n + 1)` elements of `S`, each of rank
`r`, has rank at most `r - 1`. -/
theorem corollaryNew {n r : ℕ} (hr : 1 ≤ r) (S : Set (Matrix (Fin n) (Fin n) K))
    (hdrop : ∃ L : ℕ, ∀ (w : List (Matrix (Fin n) (Fin n) K)),
      w.length = L → (∀ M ∈ w, M ∈ S) → w.prod.rank ≤ r - 1)
    (w : List (Matrix (Fin n) (Fin n) K)) (hw_len : w.length = 2 ^ (n + 1))
    (hw_mem : ∀ M ∈ w, M ∈ S) (hw_rank_each : ∀ M ∈ w, M.rank = r) :
    w.prod.rank ≤ r - 1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨L, hL⟩ := hdrop
  let mat : ℕ → Matrix (Fin n) (Fin n) K := fun i ↦ if hi : i < w.length then w[i] else 1
  have hmat_eq : ∀ i (hi : i < w.length), mat i = w[i] := fun i hi ↦ dite_eq_left hi
  have hmat_mem : ∀ i < w.length, mat i ∈ S := by
    intro i hi
    rw [hmat_eq i hi]
    exact hw_mem w[i] (List.getElem_mem hi)
  have hmat_rank : ∀ i < w.length, (mat i).rank = r := by
    intro i hi
    rw [hmat_eq i hi]
    exact hw_rank_each w[i] (List.getElem_mem hi)
  have hslice_eq : ∀ (a len : ℕ), a + len ≤ w.length →
      (w.drop a).take len = (List.range len).map (fun k ↦ mat (a + k)) := by
    intro a len hle
    have hlen_eq :
        ((w.drop a).take len).length = ((List.range len).map (fun k ↦ mat (a + k))).length := by
      simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
      omega
    refine List.ext_getElem hlen_eq fun idx h1 h2 ↦ ?_
    have hidx_lt : idx < len := by
      simp only [List.length_take, List.length_drop] at h1
      omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    exact (hmat_eq (a + idx) (by omega)).symm
  have hw_rank : w.prod.rank = r := by
    have hle : w.prod.rank ≤ r := by
      cases hw : w with
      | nil =>
        have hlen0 : (0 : ℕ) = 2 ^ (n + 1) := by simpa [hw] using hw_len
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        omega
      | cons M tl =>
        rw [List.prod_cons]
        have hM_mem : M ∈ w := hw ▸ List.mem_cons_self
        exact (Matrix.rank_mul_le_left M tl.prod).trans (hw_rank_each M hM_mem).le
    omega
  have hslice_rank : ∀ (a b : ℕ), a < b → b ≤ w.length →
      ((List.range (b - a)).map (fun k ↦ mat (a + k))).prod.rank = r := by
    intro a b hab hb
    have hsplit : w = w.take a ++ ((w.drop a).take (b - a) ++ w.drop b) := by
      conv_lhs => rw [← List.take_append_drop a w]
      congr 1
      have hdrop_eq : w.drop a = (w.drop a).take (b - a) ++ (w.drop a).drop (b - a) :=
        (List.take_append_drop (b - a) (w.drop a)).symm
      rw [List.drop_drop, show a + (b - a) = b by omega] at hdrop_eq
      exact hdrop_eq
    have hprod_eq :
        w.prod = (w.take a).prod * (((w.drop a).take (b - a)).prod * (w.drop b).prod) := by
      conv_lhs => rw [hsplit]
      simp [List.prod_append]
    have hle_mid : w.prod.rank ≤ ((w.drop a).take (b - a)).prod.rank := by
      rw [hprod_eq]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    have hmid_le_r : ((w.drop a).take (b - a)).prod.rank ≤ r := by
      have hne : ((w.drop a).take (b - a)) ≠ [] := by
        intro hnil
        have hlen0 := congrArg List.length hnil
        simp at hlen0
        omega
      obtain ⟨M, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
      have hM_mem : M ∈ w := by
        have hmem_slice : M ∈ (w.drop a).take (b - a) := hcons ▸ List.mem_cons_self
        exact List.mem_of_mem_drop (List.mem_of_mem_take hmem_slice)
      rw [hcons, List.prod_cons]
      exact (Matrix.rank_mul_le_left M tl.prod).trans (hw_rank_each M hM_mem).le
    rw [← hslice_eq a (b - a) (by omega)]
    omega
  have hw_pos : 2 ≤ w.length := by
    rw [hw_len]
    have hpow : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let m := w.length - 1
  let U : Fin m → Submodule K (Fin n → K) := fun i ↦ LinearMap.range (mat (i.1 + 1)).mulVecLin
  let V : Fin m → Submodule K (Fin n → K) := fun i ↦ LinearMap.ker (mat i.1).mulVecLin
  have hdiag : ∀ i : Fin m, Module.finrank K ↥(U i ⊓ V i) ≤ 0 := by
    intro i
    have hr2 : (mat i.1 * mat (i.1 + 1)).rank = r := by
      have h2 := hslice_rank i.1 (i.1 + 2) (by omega) (by omega)
      simpa [List.range_succ] using h2
    have hcomp : LinearMap.ker ((mat i.1).mulVecLin.comp (mat (i.1 + 1)).mulVecLin) =
        LinearMap.ker (mat (i.1 + 1)).mulVecLin := by
      refine (Submodule.eq_of_le_of_finrank_eq
        (LinearMap.ker_le_ker_comp (mat (i.1 + 1)).mulVecLin (mat i.1).mulVecLin) ?_).symm
      have hrn1 := LinearMap.finrank_range_add_finrank_ker
        ((mat i.1).mulVecLin.comp (mat (i.1 + 1)).mulVecLin)
      have hrn2 := LinearMap.finrank_range_add_finrank_ker (mat (i.1 + 1)).mulVecLin
      have hrg1 : Module.finrank K (LinearMap.range
          ((mat i.1).mulVecLin.comp (mat (i.1 + 1)).mulVecLin)) = r := by
        rw [← Matrix.mulVecLin_mul, ← Matrix.rank]
        exact hr2
      have hrg2 : Module.finrank K (LinearMap.range (mat (i.1 + 1)).mulVecLin) = r := by
        rw [← Matrix.rank]
        exact hmat_rank (i.1 + 1) (by omega)
      exact Nat.add_left_cancel ((hrg2 ▸ hrn2).trans (hrg1 ▸ hrn1).symm)
    have hdisj : Disjoint (U i) (V i) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨y, rfl⟩ hxV
      have hy_ker : y ∈ LinearMap.ker ((mat i.1).mulVecLin.comp (mat (i.1 + 1)).mulVecLin) := hxV
      rw [hcomp, LinearMap.mem_ker] at hy_ker
      exact hy_ker
    rw [disjoint_iff.mp hdisj, finrank_bot]
  have hdiag_bot : ∀ i : Fin m, V i ⊓ U i = ⊥ := by
    intro i
    have h0 := hdiag i
    rw [Nat.le_zero, Submodule.finrank_eq_zero] at h0
    rwa [inf_comm] at h0
  have hoff : ∀ {i j : Fin m}, i < j → 0 < Module.finrank K ↥(U i ⊓ V j) := by
    intro i j hij
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero, Submodule.finrank_eq_zero] at h0
    have h0_swap : V j ⊓ U i = ⊥ := by rwa [inf_comm] at h0
    let pref := (List.range (i.1 + 1)).map mat
    let mid := (List.range (j.1 - i.1)).map (fun k ↦ mat (i.1 + 1 + k))
    let suff := (List.range (w.length - (j.1 + 1))).map (fun k ↦ mat (j.1 + 1 + k))
    have hpref_rk : pref.prod.rank = r := by
      simpa [pref] using hslice_rank 0 (i.1 + 1) (by omega) (by omega)
    have hmid_rk : mid.prod.rank = r := by
      have h := hslice_rank (i.1 + 1) (j.1 + 1) (by omega) (by omega)
      simpa [mid, show j.1 + 1 - (i.1 + 1) = j.1 - i.1 by omega] using h
    have hsuff_rk : suff.prod.rank = r :=
      hslice_rank (j.1 + 1) w.length (by omega) le_rfl
    have hpref_ker : LinearMap.ker pref.prod.mulVecLin = V i := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · have hpref_split : pref = (List.range i.1).map mat ++ [mat i.1] := by
          simp [pref, List.range_succ]
        rw [hpref_split, List.prod_append, List.prod_singleton, Matrix.mulVecLin_mul]
        exact LinearMap.ker_le_ker_comp
          (mat i.1).mulVecLin ((List.range i.1).map mat).prod.mulVecLin
      · have hrn1 := LinearMap.finrank_range_add_finrank_ker pref.prod.mulVecLin
        have hrn2 := LinearMap.finrank_range_add_finrank_ker (mat i.1).mulVecLin
        have hrg1 : Module.finrank K (LinearMap.range pref.prod.mulVecLin) = r := by
          rw [← Matrix.rank]; exact hpref_rk
        have hrg2 : Module.finrank K (LinearMap.range (mat i.1).mulVecLin) = r := by
          rw [← Matrix.rank]; exact hmat_rank i.1 (by omega)
        exact Nat.add_left_cancel ((hrg2 ▸ hrn2).trans (hrg1 ▸ hrn1).symm)
    have hmid_range : LinearMap.range mid.prod.mulVecLin = U i := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · have hmid_split : mid = mat (i.1 + 1) ::
            (List.range (j.1 - i.1 - 1)).map (fun k ↦ mat (i.1 + 2 + k)) := by
          refine List.ext_getElem (by simp [mid]; omega) fun idx h1 h2 ↦ ?_
          cases idx with
          | zero => simp [mid]
          | succ idx =>
            simp only [mid, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
            congr 1
            omega
        rw [hmid_split, List.prod_cons, Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range
          ((List.range (j.1 - i.1 - 1)).map (fun k ↦ mat (i.1 + 2 + k))).prod.mulVecLin
          (mat (i.1 + 1)).mulVecLin
      · have hri : (mat (i.1 + 1)).rank = r := hmat_rank (i.1 + 1) (by omega)
        simpa [U, Matrix.rank] using hmid_rk.trans hri.symm
    have hmid_ker : LinearMap.ker mid.prod.mulVecLin = V j := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · have hmid_split : mid =
            (List.range (j.1 - (i.1 + 1))).map (fun k ↦ mat (i.1 + 1 + k)) ++ [mat j.1] := by
          have hlen : j.1 - i.1 = (j.1 - (i.1 + 1)) + 1 := by omega
          have hidx : i.1 + 1 + (j.1 - (i.1 + 1)) = j.1 := by omega
          simp [mid, hlen, List.range_succ, hidx]
        rw [hmid_split, List.prod_append, List.prod_singleton, Matrix.mulVecLin_mul]
        exact LinearMap.ker_le_ker_comp (mat j.1).mulVecLin
          ((List.range (j.1 - (i.1 + 1))).map (fun k ↦ mat (i.1 + 1 + k))).prod.mulVecLin
      · have hrn1 := LinearMap.finrank_range_add_finrank_ker mid.prod.mulVecLin
        have hrn2 := LinearMap.finrank_range_add_finrank_ker (mat j.1).mulVecLin
        have hrg1 : Module.finrank K (LinearMap.range mid.prod.mulVecLin) = r := by
          rw [← Matrix.rank]; exact hmid_rk
        have hrg2 : Module.finrank K (LinearMap.range (mat j.1).mulVecLin) = r := by
          rw [← Matrix.rank]; exact hmat_rank j.1 (by omega)
        exact Nat.add_left_cancel ((hrg2 ▸ hrn2).trans (hrg1 ▸ hrn1).symm)
    have hsuff_range : LinearMap.range suff.prod.mulVecLin = U j := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · have hsuff_split : suff = mat (j.1 + 1) ::
            (List.range (w.length - (j.1 + 2))).map (fun k ↦ mat (j.1 + 2 + k)) := by
          refine List.ext_getElem (by simp [suff]; omega) fun idx h1 h2 ↦ ?_
          cases idx with
          | zero => simp [suff]
          | succ idx =>
            simp only [suff, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
            congr 1
            omega
        rw [hsuff_split, List.prod_cons, Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range
          ((List.range (w.length - (j.1 + 2))).map (fun k ↦ mat (j.1 + 2 + k))).prod.mulVecLin
          (mat (j.1 + 1)).mulVecLin
      · have hrj1 : (mat (j.1 + 1)).rank = r := hmat_rank (j.1 + 1) (by omega)
        simpa [U, Matrix.rank] using hsuff_rk.trans hrj1.symm
    have hpump_mid : ∀ M : ℕ,
        ((List.replicate (M + 1) mid).flatten).prod.rank = r ∧
          LinearMap.range ((List.replicate (M + 1) mid).flatten).prod.mulVecLin = U i ∧
          LinearMap.ker ((List.replicate (M + 1) mid).flatten).prod.mulVecLin = V j := by
      intro M
      induction M with
      | zero =>
        simpa using And.intro hmid_rk (And.intro hmid_range hmid_ker)
      | succ M ih =>
        obtain ⟨ih_rk, ih_range, ih_ker⟩ := ih
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
        obtain ⟨rk', rng', ker'⟩ :=
          rank_append_eq_of_disjoint_ker_range _ _ ih_rk hmid_rk
            (by rw [ih_ker, hmid_range]; exact h0_swap)
        exact ⟨rk', rng'.trans ih_range, ker'.trans hmid_ker⟩
    obtain ⟨hmidL_rk, hmidL_range, hmidL_ker⟩ := hpump_mid L
    have hpm_disj : LinearMap.ker pref.prod.mulVecLin ⊓
        LinearMap.range ((List.replicate (L + 1) mid).flatten).prod.mulVecLin = ⊥ := by
      rw [hpref_ker, hmidL_range]
      exact hdiag_bot i
    obtain ⟨hpm_rk, _, hpm_ker⟩ :=
      rank_append_eq_of_disjoint_ker_range pref ((List.replicate (L + 1) mid).flatten)
        hpref_rk hmidL_rk hpm_disj
    have hpms_disj : LinearMap.ker (pref ++ (List.replicate (L + 1) mid).flatten).prod.mulVecLin ⊓
        LinearMap.range suff.prod.mulVecLin = ⊥ := by
      rw [hpm_ker, hmidL_ker, hsuff_range]
      exact hdiag_bot j
    obtain ⟨hWN_rank_eq, _, _⟩ :=
      rank_append_eq_of_disjoint_ker_range
        (pref ++ (List.replicate (L + 1) mid).flatten) suff hpm_rk hsuff_rk hpms_disj
    let W_N := pref ++ (List.replicate (L + 1) mid).flatten ++ suff
    change W_N.prod.rank = r at hWN_rank_eq
    have hmid_len : 1 ≤ mid.length := by simp [mid]; omega
    have hWN_len : L ≤ W_N.length := by
      have hflat : (List.replicate (L + 1) mid).flatten.length = (L + 1) * mid.length := by simp
      have hmul : L + 1 ≤ (L + 1) * mid.length := Nat.le_mul_of_pos_right _ (by omega)
      simp only [W_N, List.length_append, hflat]
      omega
    have hWN_mem : ∀ M ∈ W_N, M ∈ S := by
      intro M hM
      rcases List.mem_append.mp hM with hpm | hs
      · rcases List.mem_append.mp hpm with hp | hm
        · rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
          rw [List.mem_range] at hk
          exact hmat_mem k (by omega)
        · rcases List.mem_flatten.mp hm with ⟨l, hl_rep, hM_l⟩
          rcases List.mem_replicate.mp hl_rep with ⟨_, rfl⟩
          rcases List.mem_map.mp hM_l with ⟨k, hk, rfl⟩
          rw [List.mem_range] at hk
          exact hmat_mem (i.1 + 1 + k) (by omega)
      · rcases List.mem_map.mp hs with ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        exact hmat_mem (j.1 + 1 + k) (by omega)
    have htake_L : (W_N.take L).length = L := List.length_take_of_le hWN_len
    have htake_mem : ∀ M ∈ W_N.take L, M ∈ S := fun M hM ↦ hWN_mem M (List.mem_of_mem_take hM)
    have htake_rank : (W_N.take L).prod.rank ≤ r - 1 := hL (W_N.take L) htake_L htake_mem
    have hWN_rank_le : W_N.prod.rank ≤ (W_N.take L).prod.rank := by
      have hsp : W_N = W_N.take L ++ W_N.drop L := (List.take_append_drop L W_N).symm
      conv_lhs => rw [hsp, List.prod_append]
      exact Matrix.rank_mul_le_left _ _
    clear * - hw_rank hWN_rank_eq hWN_rank_le htake_rank hnot
    omega
  have hr_le_n : r ≤ n := by
    rw [← hmat_rank 0 (by omega)]
    exact (Matrix.rank_le_card_height (mat 0)).trans (by simp)
  have hn_pos : 1 ≤ n := by omega
  have h2_le_2n : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_pos
  have hbound := theoremHF U V hdiag hoff
  dsimp only [m] at hbound
  simp only [Module.finrank_fin_fun, Nat.sub_zero] at hbound
  rw [hw_len, pow_succ'] at hbound
  generalize 2 ^ n = x at hbound h2_le_2n
  clear * - hbound h2_le_2n
  omega

/-- Iterated rank-drop bound (`(2 ^ (n + 1)) ^ (n - 1) = 2 ^ (n ^ 2 - 1)`, Section 6
`\label{sectionBollobas}`, lines 1074–1078): if `S` is a set of `n × n` matrices (`n ≥ 1`) over a
field `K` such that every sufficiently long product of elements of `S` has rank at most `1`, then
every product of length `2 ^ (n ^ 2 - 1)` has rank at most `1`. -/
theorem rank_le_one_of_length_ge {n : ℕ} (hn : 1 ≤ n) (S : Set (Matrix (Fin n) (Fin n) K))
    (hdrop : ∃ L : ℕ, ∀ (w : List (Matrix (Fin n) (Fin n) K)),
      w.length = L → (∀ M ∈ w, M ∈ S) → w.prod.rank ≤ 1)
    (w : List (Matrix (Fin n) (Fin n) K)) (hw_len : w.length = 2 ^ (n ^ 2 - 1))
    (hw_mem : ∀ M ∈ w, M ∈ S) :
    w.prod.rank ≤ 1 := by
  have hiter : ∀ (d : ℕ) (u : List (Matrix (Fin n) (Fin n) K)),
      u.length = (2 ^ (n + 1)) ^ d → (∀ M ∈ u, M ∈ S) → u.prod.rank ≤ max 1 (n - d) := by
    intro d
    induction d with
    | zero =>
      intro u hu _
      cases u with
      | nil => simp at hu
      | cons M tl =>
        simp only [pow_zero, List.length_cons] at hu
        have htl : tl = [] := List.length_eq_zero_iff.mp (by omega)
        subst htl
        simp only [List.prod_cons, List.prod_nil, mul_one, Nat.sub_zero]
        exact (Matrix.rank_le_card_height M).trans (by simp [hn])
    | succ d ih =>
      intro u hu_len hu_mem
      let B := (2 ^ (n + 1)) ^ d
      have hB_pos : 1 ≤ B := Nat.one_le_pow d _ (Nat.two_pow_pos (n + 1))
      have h2_pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have hu_mul : u.length = 2 ^ (n + 1) * B := by
        rw [hu_len, pow_succ, mul_comm]
      by_cases hnd : n - d ≤ 1
      · have hu_ge : B ≤ u.length := by
          rw [hu_mul]
          exact Nat.le_mul_of_pos_left B h2_pos
        have hsp : u = u.take B ++ u.drop B := (List.take_append_drop B u).symm
        have htake_rk := ih (u.take B) (List.length_take_of_le hu_ge)
          (fun M hM ↦ hu_mem M (List.mem_of_mem_take hM))
        have hu_rk : u.prod.rank ≤ (u.take B).prod.rank := by
          conv_lhs => rw [hsp, List.prod_append]
          exact Matrix.rank_mul_le_left _ _
        have hmax1 : max 1 (n - d) = 1 := Nat.max_eq_left hnd
        have hmax2 : max 1 (n - (d + 1)) = 1 := Nat.max_eq_left (by omega)
        omega
      · push Not at hnd
        let r := n - d
        let chunks := chunkListN B (2 ^ (n + 1)) u
        let blocks := chunks.map List.prod
        let S' : Set (Matrix (Fin n) (Fin n) K) :=
          {M | ∃ v : List (Matrix (Fin n) (Fin n) K), v.length = B ∧ (∀ X ∈ v, X ∈ S) ∧ v.prod = M}
        have hS'_le_r : ∀ M ∈ S', M.rank ≤ r := by
          rintro M ⟨v, hv_len, hv_mem, rfl⟩
          have hv_rk := ih v hv_len hv_mem
          rw [Nat.max_eq_right (by omega)] at hv_rk
          exact hv_rk
        have hblocks_mem : ∀ M ∈ blocks, M ∈ S' := by
          intro M hM
          rcases List.mem_map.mp hM with ⟨v, hv_chunk, rfl⟩
          obtain ⟨hv_len, hv_mem⟩ := mem_chunkListN_spec B (2 ^ (n + 1)) u hu_mul hv_chunk
          exact ⟨v, hv_len, fun X hX ↦ hu_mem X (hv_mem X hX), rfl⟩
        by_cases hex_low : ∃ M ∈ blocks, M.rank ≤ r - 1
        · obtain ⟨M, hM_mem, hM_rk⟩ := hex_low
          rcases List.mem_map.mp hM_mem with ⟨v, hv_chunk, rfl⟩
          have hflat : chunks.flatten = u := flatten_chunkListN B (2 ^ (n + 1)) u hu_mul
          obtain ⟨l₁, l₂, hchunks_eq⟩ := List.append_of_mem hv_chunk
          have hu_split : u = l₁.flatten ++ (v ++ l₂.flatten) := by
            rw [← hflat, hchunks_eq, List.flatten_append, List.flatten_cons]
          have hrk : u.prod.rank ≤ v.prod.rank := by
            conv_lhs => rw [hu_split]
            simp only [List.prod_append]
            exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
          omega
        · push Not at hex_low
          have hblocks_rank : ∀ M ∈ blocks, M.rank = r := by
            intro M hM
            have hle := hS'_le_r M (hblocks_mem M hM)
            have hgt := hex_low M hM
            omega
          have hS'_drop : ∃ L' : ℕ, ∀ (bs : List (Matrix (Fin n) (Fin n) K)),
              bs.length = L' → (∀ M ∈ bs, M ∈ S') → bs.prod.rank ≤ r - 1 := by
            obtain ⟨L, hL⟩ := hdrop
            refine ⟨L + 1, fun bs hbs_len hbs_mem ↦ ?_⟩
            have hflat_ex : ∀ (l : List (Matrix (Fin n) (Fin n) K)),
                (∀ M ∈ l, M ∈ S') → ∃ v : List (Matrix (Fin n) (Fin n) K),
                  v.length = l.length * B ∧ (∀ X ∈ v, X ∈ S) ∧ v.prod = l.prod := by
              intro l
              induction l with
              | nil => intro _; exact ⟨[], by simp, by simp, rfl⟩
              | cons b tl ihl =>
                intro hl
                obtain ⟨vb, hvb_len, hvb_mem, hvb_prod⟩ := hl b List.mem_cons_self
                obtain ⟨vtl, hvtl_len, hvtl_mem, hvtl_prod⟩ :=
                  ihl fun M hM ↦ hl M (List.mem_cons_of_mem b hM)
                refine ⟨vb ++ vtl, ?_, ?_, ?_⟩
                · simp [hvb_len, hvtl_len, Nat.succ_mul, Nat.add_comm]
                · intro X hX
                  rcases List.mem_append.mp hX with hX | hX
                  · exact hvb_mem X hX
                  · exact hvtl_mem X hX
                · simp [List.prod_append, hvb_prod, hvtl_prod]
            obtain ⟨v_all, hv_len, hv_mem, hv_prod⟩ := hflat_ex bs hbs_mem
            have hv_ge_L : L ≤ v_all.length := by
              rw [hv_len, hbs_len]
              have : L + 1 ≤ (L + 1) * B := Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hsp : v_all = v_all.take L ++ v_all.drop L := (List.take_append_drop L v_all).symm
            have htake_rk := hL (v_all.take L) (List.length_take_of_le hv_ge_L)
              (fun X hX ↦ hv_mem X (List.mem_of_mem_take hX))
            have h_all_rk : v_all.prod.rank ≤ 1 := by
              conv_lhs => rw [hsp, List.prod_append]
              exact (Matrix.rank_mul_le_left _ _).trans htake_rk
            rw [← hv_prod]
            omega
          have hcor := corollaryNew (by omega : 1 ≤ r) S' hS'_drop
            blocks (by simp [blocks, chunks, length_chunkListN]) hblocks_mem hblocks_rank
          have hu_prod_eq : blocks.prod = u.prod :=
            prod_map_prod_chunkListN B (2 ^ (n + 1)) u hu_mul
          rw [← hu_prod_eq]
          have hmax : max 1 (n - (d + 1)) = r - 1 := by
            have : n - (d + 1) = r - 1 := by omega
            rw [this]
            omega
          rwa [hmax]
  have hexp : (2 ^ (n + 1)) ^ (n - 1) = 2 ^ (n ^ 2 - 1) := by
    rw [← pow_mul]
    congr 1
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
  have hres := hiter (n - 1) w (hw_len.trans hexp.symm) hw_mem
  have hsub : n - (n - 1) = 1 := by omega
  rw [hsub, max_self] at hres
  exact hres

end MatrixRankDrop

end Papers.arxiv_2604_11212
