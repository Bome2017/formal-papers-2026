module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22297.TransversalPartition

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Additive Extensions, Faithfulness, Maximality, and the $m$-Flat Obstruction

This module formalizes the second part of Section 3 (`\label{sec:ext}`) of Alderson
(`arXiv:2607.22297v1`) under standard Lean axioms:

1. Faithful additive extensions from $(km - m - 1)$-flats disjoint from `fatPoints`
   (`exists_faithful_additiveExtension_of_disjoint_flat`, `rem:faithfulext`) and the geometric
   characterization of additive extendability
   (`isAdditivelyExtendable_iff_exists_disjoint_flat`, `prop:addext`).
2. Three-way characterization of additive maximality (`isAdditivelyMaximal_tfae`, `cor:addmax`).
3. The $m$-flat non-containment obstruction for extendable codes
   (`not_mFlat_subset_fatPoints_of_isExtendable`, `prop:mflat`).

## Main declarations

* `exists_faithful_additiveExtension_of_disjoint_flat`
* `isAdditivelyExtendable_iff_exists_disjoint_flat`
* `isAdditivelyMaximal_tfae`
* `not_mFlat_subset_fatPoints_of_isExtendable`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Proposition `\label{prop:addext}` and Remark `\label{rem:faithfulext}`:
  `exists_faithful_additiveExtension_of_disjoint_flat`,
  `isAdditivelyExtendable_iff_exists_disjoint_flat`.
* Corollary `\label{cor:addmax}`: `isAdditivelyMaximal_tfae`.
* Proposition `\label{prop:mflat}`: `not_mFlat_subset_fatPoints_of_isExtendable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. Additive Extensions, Faithfulness, Maximality, and the $m$-Flat Obstruction -/

section AdditiveExtensions

private theorem hammingDist_succAbove_add {n : ℕ} {α : Type*} [DecidableEq α]
    (j : Fin (n + 1)) (x y : Fin (n + 1) → α) :
    hammingDist x y =
      (if x j ≠ y j then 1 else 0) +
        hammingDist (fun i : Fin n ↦ x (j.succAbove i))
          (fun i : Fin n ↦ y (j.succAbove i)) := by
  unfold hammingDist
  simp only [Finset.card_filter]
  exact Fin.sum_univ_succAbove (fun r : Fin (n + 1) ↦ if x r ≠ y r then 1 else 0) j

private lemma exists_submodule_le_finrank_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {U : Submodule F V} {t : ℕ}
    (ht : t ≤ Module.finrank F U) :
    ∃ W : Submodule F V, W ≤ U ∧ Module.finrank F W = t := by
  let bU := Module.finBasis F U
  let f : Fin t → U := fun i ↦ bU ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩
  have hli : LinearIndependent F f :=
    bU.linearIndependent.comp (fun i : Fin t ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩)
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let W₀ : Submodule F U := Submodule.span F (Set.range f)
  refine ⟨Submodule.map U.subtype W₀, Submodule.map_subtype_le U W₀, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hli, Fintype.card_fin]

private lemma dotProductBilin_nondegenerate (F : Type*) [Field F] (r : ℕ) :
    (dotProductBilin F F : LinearMap.BilinForm F (Fin r → F)).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · ext s
    have h0 : x ⬝ᵥ Pi.single s (1 : F) = 0 := by simpa using hx (Pi.single s 1)
    simpa [dotProduct, Pi.single_apply] using h0
  · ext s
    have h0 : Pi.single s (1 : F) ⬝ᵥ y = 0 := by simpa using hy (Pi.single s 1)
    simpa [dotProduct, Pi.single_apply] using h0

private lemma dotProductBilin_isRefl (F : Type*) [Field F] (r : ℕ) :
    (dotProductBilin F F : LinearMap.BilinForm F (Fin r → F)).IsRefl := fun x y hxy ↦ by
  change x ⬝ᵥ y = 0 at hxy
  change y ⬝ᵥ x = 0
  rwa [dotProduct_comm]

private lemma submodule_nullFlat_eq_orthogonal_coordFlat {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n r m : ℕ} (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    (nullFlat ε j).submodule =
      LinearMap.BilinForm.orthogonal (dotProductBilin F F) (coordFlat b ε j).submodule := by
  ext v
  rw [submodule_nullFlat, LinearMap.BilinForm.mem_orthogonal_iff]
  exact mem_ker_coordMap_iff_forall_coordFlat_dotProduct b ε j v

private lemma finrank_coordFlat_add_finrank_nullFlat {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n r m : ℕ} (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    Module.finrank F (coordFlat b ε j).submodule + Module.finrank F (nullFlat ε j).submodule =
      r := by
  rw [submodule_nullFlat_eq_orthogonal_coordFlat b ε j]
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    (dotProductBilin_isRefl F r) (coordFlat b ε j).submodule
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot (dotProductBilin_nondegenerate F r),
    inf_bot_eq, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hsum
  exact hsum

private noncomputable def exists_surjective_linearMap_ker_eq {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {k : ℕ} (hk : 1 ≤ k)
    (Λ : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F))
    (hΛ : Module.finrank F Λ.submodule = k * Module.finrank F E - Module.finrank F E) :
    {ρ : (Fin (k * Module.finrank F E) → F) →ₗ[F] E //
      LinearMap.ker ρ = Λ.submodule ∧ Function.Surjective ρ} := by
  let m := Module.finrank F E
  let V := Fin (k * m) → F
  have hm_le : m ≤ k * m := Nat.le_mul_of_pos_left m hk
  have hΛ' : Module.finrank F Λ.submodule = k * m - m := hΛ
  have hsum : Module.finrank F (V ⧸ Λ.submodule) + Module.finrank F Λ.submodule = k * m := by
    simpa [V, Module.finrank_pi] using Submodule.finrank_quotient_add_finrank Λ.submodule
  have hdimQ : Module.finrank F (V ⧸ Λ.submodule) = m := by omega
  let eQ : (V ⧸ Λ.submodule) ≃ₗ[F] E :=
    (Module.finBasis F (V ⧸ Λ.submodule)).equiv (Module.finBasis F E) (finCongr hdimQ)
  let ρ : V →ₗ[F] E := eQ.toLinearMap.comp Λ.submodule.mkQ
  have hker : LinearMap.ker ρ = Λ.submodule := by
    ext v
    simp [ρ]
  have hsurj : Function.Surjective ρ := eQ.surjective.comp (Submodule.mkQ_surjective _)
  exact ⟨ρ, hker, hsurj⟩

/-- Given a $(km - m - 1)$-flat `Λ` disjoint from `fatPoints (dualSystem ε) d`, there exists a
faithful extending coordinate yielding an additive $(n + 1, k, d + 1)_{q^m/q}$-extension `C'`
whose last coordinate is surjective onto `E` (`rem:faithfulext`). -/
theorem exists_faithful_additiveExtension_of_disjoint_flat {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C)
    (ε : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C)
    (Λ : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F))
    (hdim : Module.finrank F Λ.submodule = k * Module.finrank F E - Module.finrank F E)
    (hdisj : Disjoint (Λ : Set (ℙ F (Fin (k * Module.finrank F E) → F)))
      (fatPoints (dualSystem ε) d)) :
    ∃ (C' : Submodule F (Fin (n + 1) → E))
      (ε' : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C'),
      IsAdditiveCode F E (n + 1) k (d + 1) C' ∧
        punctureLast (C' : Set (Fin (n + 1) → E)) = (C : Set (Fin n → E)) ∧
        Function.Surjective (fun c : C' ↦ (c : Fin (n + 1) → E) (Fin.last n)) ∧
        (∀ j : Fin n, coordMap ε' j.castSucc = coordMap ε j) ∧
        nullFlat ε' (Fin.last n) = Λ ∧
        (IsFaithfulCode C → IsFaithfulCode C') ∧
        (IsNondegenerateCode C → IsNondegenerateCode C') := by
  have _ : Finite F := hC.finite_left
  have _ : Finite E := hC.finite_right
  let _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hbounds := hC.isGeneralCode.bounds
  obtain ⟨ρ, hkerρ, hsurjρ⟩ := exists_surjective_linearMap_ker_eq hC.one_le_k Λ hdim
  let enc' : (Fin (k * Module.finrank F E) → F) →ₗ[F] (Fin (n + 1) → E) :=
    { toFun := fun v ↦ Fin.snoc (ε v : Fin n → E) (ρ v)
      map_add' := fun u v ↦ by
        ext i
        cases i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      map_smul' := fun a v ↦ by
        ext i
        cases i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
  have henc'_inj : Function.Injective enc' := by
    intro u v huv
    apply ε.injective
    apply Subtype.ext
    ext j
    simpa [enc', Fin.snoc_castSucc] using congrFun huv j.castSucc
  let C' : Submodule F (Fin (n + 1) → E) := LinearMap.range enc'
  let ε' : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C' :=
    LinearEquiv.ofInjective enc' henc'_inj
  have hdimC' : Module.finrank F C' = k * Module.finrank F E := by
    rw [← ε'.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hpunc : punctureLast (C' : Set (Fin (n + 1) → E)) = (C : Set (Fin n → E)) := by
    ext y
    rw [mem_punctureLast_iff]
    constructor
    · rintro ⟨w, hwC', hy⟩
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hwC'
      have hEq : (ε v : Fin n → E) = y := funext fun j ↦ by
        simpa [enc', Fin.snoc_castSucc] using hy j
      rw [← hEq]
      exact (ε v).2
    · intro hyC
      let v := ε.symm ⟨y, hyC⟩
      refine ⟨enc' v, LinearMap.mem_range.mpr ⟨v, rfl⟩, fun j ↦ ?_⟩
      have hv : (ε v : Fin n → E) = y := congrArg Subtype.val (ε.apply_symm_apply ⟨y, hyC⟩)
      simpa [enc', Fin.snoc_castSucc] using congrFun hv j
  have hntC' : (C' : Set (Fin (n + 1) → E)).Nontrivial := by
    have hntC := (isGeneralCode_iff.mp hC.isGeneralCode).2.2.2.1
    rw [← hpunc, punctureLast_def, punctureAtCoord_def] at hntC
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩ := hntC
    exact ⟨x, hx, y, hy, fun h ↦ hne (by subst h; rfl)⟩
  have hd_ge : d + 1 ≤ Set.hammingMinDist (C' : Set (Fin (n + 1) → E)) := by
    rw [Set.le_hammingMinDist_iff hntC']
    rintro _ hu _ hv huv
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hu
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hv
    have hne : u ≠ v := fun h ↦ huv (by subst h; rfl)
    have hsplit := hammingDist_succAbove_add (Fin.last n) (enc' u) (enc' v)
    simp only [enc', LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Fin.succAbove_last,
      Fin.snoc_castSucc] at hsplit
    change hammingDist (Fin.snoc (ε u : Fin n → E) (ρ u) : Fin (n + 1) → E)
        (Fin.snoc (ε v : Fin n → E) (ρ v) : Fin (n + 1) → E) =
      (if ρ u ≠ ρ v then 1 else 0) + hammingDist (ε u : Fin n → E) (ε v : Fin n → E) at hsplit
    dsimp only [enc', LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsplit]
    by_cases hρ : ρ u = ρ v
    · have hker_mem : u - v ∈ Λ.submodule := by
        rw [← hkerρ, LinearMap.mem_ker, map_sub, hρ, sub_self]
      have hP_mem : Projectivization.mk F (u - v) (sub_ne_zero.mpr hne) ∈ Λ :=
        (Projectivization.Subspace.mem_submodule_iff Λ (sub_ne_zero.mpr hne)).mp hker_mem
      have hnotfat : foldNumber (dualSystem ε)
          (Projectivization.mk F (u - v) (sub_ne_zero.mpr hne)) ≠ n - d := fun hfat ↦
        (Set.disjoint_left.mp hdisj) hP_mem (mem_fatPoints_iff.mpr hfat)
      have hle := foldNumber_le_sub_dist hC ε (Projectivization.mk F (u - v) (sub_ne_zero.mpr hne))
      have hadd := hammingDist_encode_add_foldNumber ε hne
      omega
    · have hd_old : d ≤ hammingDist (ε u : Fin n → E) (ε v : Fin n → E) := by
        rw [← hC.hammingMinDist_eq]
        exact Set.hammingMinDist_le (ε u).2 (ε v).2 (fun h ↦ hne (ε.injective (Subtype.ext h)))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (not_not.mp h) hρ)]
      omega
  have hd_le : Set.hammingMinDist (C' : Set (Fin (n + 1) → E)) ≤ d + 1 := by
    obtain ⟨P, hP⟩ := fatPoints_nonempty hC ε
    induction P using Projectivization.ind with | h v hv =>
    have hvρ : ρ v ≠ 0 := fun h0 ↦ (Set.disjoint_left.mp hdisj)
      ((Projectivization.Subspace.mem_submodule_iff Λ hv).mp
        (hkerρ ▸ LinearMap.mem_ker.mpr h0)) hP
    have hne0 : enc' v ≠ 0 := fun h ↦ hvρ (by
      have hlast := congrFun h (Fin.last n)
      simpa [enc', Fin.snoc_last] using hlast)
    have hadd := hammingDist_encode_add_foldNumber ε (lam := v) (μ := 0) (by simpa using hv)
    simp only [sub_zero, map_zero, ZeroMemClass.coe_zero] at hadd
    rw [mem_fatPoints_iff] at hP
    have hdist_v : hammingDist (ε v : Fin n → E) 0 = d := by omega
    have hsplit := hammingDist_succAbove_add (Fin.last n) (enc' v) (0 : Fin (n + 1) → E)
    simp only [enc', LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Pi.zero_apply,
      Fin.succAbove_last, Fin.snoc_castSucc] at hsplit
    change hammingDist (Fin.snoc (ε v : Fin n → E) (ρ v) : Fin (n + 1) → E) 0 =
      (if ρ v ≠ 0 then 1 else 0) + hammingDist (ε v : Fin n → E) 0 at hsplit
    have hle := Set.hammingMinDist_le (x := enc' v) (y := 0)
      (LinearMap.mem_range.mpr ⟨v, rfl⟩) C'.zero_mem hne0
    dsimp only [enc', LinearMap.coe_mk, AddHom.coe_mk] at hle
    rw [hsplit, ite_eq_left_iff.mpr (fun h ↦ absurd (not_not.mp h) hvρ)] at hle
    change Set.hammingMinDist (C' : Set (Fin (n + 1) → E)) ≤
      1 + hammingDist (ε v : Fin n → E) 0 at hle
    omega
  have hC' : IsAdditiveCode F E (n + 1) k (d + 1) C' := by
    rw [isAdditiveCode_iff]
    exact ⟨hC.finite_left, hC.finite_right, hC.one_le_k, Nat.le_succ_of_le hC.k_le_n, hdimC',
      le_antisymm hd_le hd_ge⟩
  have hsurj_last : Function.Surjective (fun c : C' ↦ (c : Fin (n + 1) → E) (Fin.last n)) := by
    intro y
    obtain ⟨v, rfl⟩ := hsurjρ y
    refine ⟨ε' v, ?_⟩
    change (enc' v) (Fin.last n) = ρ v
    simp [enc']
  have hcoord_cast : ∀ j : Fin n, coordMap ε' j.castSucc = coordMap ε j := by
    intro j
    apply LinearMap.ext; intro v
    rw [coordMap_apply, coordMap_apply]
    change (enc' v) j.castSucc = (ε v : Fin n → E) j
    simp [enc']
  have hnull_last : nullFlat ε' (Fin.last n) = Λ := by
    apply Projectivization.Subspace.submodule.injective
    rw [submodule_nullFlat, ← hkerρ]
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, coordMap_apply]
    change (enc' v) (Fin.last n) = 0 ↔ ρ v = 0
    simp [enc']
  refine ⟨C', ε', hC', hpunc, hsurj_last, hcoord_cast, hnull_last, ?_, ?_⟩
  · intro hf
    rw [isFaithfulCode_iff] at hf ⊢
    intro i
    cases i using Fin.lastCases with
    | last => exact hsurj_last
    | cast j =>
      intro y
      obtain ⟨c, hc⟩ := hf j y
      refine ⟨ε' (ε.symm c), ?_⟩
      rw [← hc]
      change (enc' (ε.symm c)) j.castSucc = (c : Fin n → E) j
      simp [enc']
  · intro hnd
    rw [isNondegenerateCode_iff] at hnd ⊢
    intro i
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨c, hc⟩ := hsurj_last 1
      exact ⟨c.1, c.2, by dsimp only at hc; rw [hc]; exact one_ne_zero⟩
    | cast j =>
      obtain ⟨c, hcC, hcj⟩ := hnd j
      let v := ε.symm ⟨c, hcC⟩
      refine ⟨enc' v, LinearMap.mem_range.mpr ⟨v, rfl⟩, ?_⟩
      have hc_eq : (ε v : Fin n → E) = c := congrArg Subtype.val (ε.apply_symm_apply ⟨c, hcC⟩)
      simpa [enc', Fin.snoc_castSucc, hc_eq] using hcj

/-- Geometric characterization of additive extendability (`prop:addext`): an additive
$(n, k, d)_{q^m/q}$-code `C` admits an additive extension if and only if there exists a
$(km - m - 1)$-flat of $\mathbb{P}_F(\mathrm{GF}(q)^{km})$ disjoint from `fatPoints`. -/
theorem isAdditivelyExtendable_iff_exists_disjoint_flat {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C)
    (ε : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C) :
    IsAdditivelyExtendable F E n k d C ↔
      ∃ Λ : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F),
        Module.finrank F Λ.submodule = k * Module.finrank F E - Module.finrank F E ∧
          Disjoint (Λ : Set (ℙ F (Fin (k * Module.finrank F E) → F)))
            (fatPoints (dualSystem ε) d) := by
  have _ : Finite F := hC.finite_left
  have _ : Finite E := hC.finite_right
  let _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hbounds := hC.isGeneralCode.bounds
  rw [isAdditivelyExtendable_iff]
  constructor
  · rintro ⟨C', hC', hext⟩
    rw [isExtensionOf_iff] at hext
    obtain ⟨j, hj⟩ := hext
    let punc : C' →ₗ[F] C :=
      { toFun := fun w ↦ ⟨fun i ↦ (w : Fin (n + 1) → E) (j.succAbove i), by
          rw [← SetLike.mem_coe, ← hj, mem_punctureAtCoord_iff]
          exact ⟨w.1, w.2, fun _ ↦ rfl⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hpunc_inj : Function.Injective punc := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw0
      have hw1 : (w : Fin (n + 1) → E) ≠ 0 := Subtype.coe_injective.ne hw0
      have hcoord : ∀ i : Fin n, (w : Fin (n + 1) → E) (j.succAbove i) = 0 := fun i ↦
        congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hw)) i
      have hsplit := hammingDist_succAbove_add j (w : Fin (n + 1) → E) 0
      simp only [Pi.zero_apply, ne_eq, hcoord, hammingDist_self, add_zero] at hsplit
      have hle : d + 1 ≤ hammingDist (w : Fin (n + 1) → E) 0 := by
        rw [← hC'.hammingMinDist_eq]
        exact Set.hammingMinDist_le w.2 C'.zero_mem hw1
      have hle1 : hammingDist (w : Fin (n + 1) → E) 0 ≤ 1 := by
        rw [hsplit]
        split_ifs <;> omega
      omega
    have hpunc_surj : Function.Surjective punc := by
      intro c
      have hc : (c : Fin n → E) ∈ punctureAtCoord j (C' : Set (Fin (n + 1) → E)) := by
        rw [hj]
        exact c.2
      obtain ⟨w, hwC', hw⟩ := mem_punctureAtCoord_iff.mp hc
      exact ⟨⟨w, hwC'⟩, Subtype.ext (funext hw)⟩
    let puncE : C' ≃ₗ[F] C := LinearEquiv.ofBijective punc ⟨hpunc_inj, hpunc_surj⟩
    let ρ : (Fin (k * Module.finrank F E) → F) →ₗ[F] E :=
      { toFun := fun v ↦ (puncE.symm (ε v) : Fin (n + 1) → E) j
        map_add' := fun u v ↦ by simp
        map_smul' := fun a v ↦ by simp }
    let Λ' := (LinearMap.ker ρ).projectivization
    have hΛ'_disj : Disjoint (Λ' : Set (ℙ F (Fin (k * Module.finrank F E) → F)))
        (fatPoints (dualSystem ε) d) := by
      rw [Set.disjoint_left]
      intro P hP hfat
      induction P using Projectivization.ind with | h v hv =>
      have hv_ker : ρ v = 0 :=
        (Submodule.mk_mem_projectivization_iff (LinearMap.ker ρ) hv).mp hP
      let w : C' := puncE.symm (ε v)
      have hw0 : (w : Fin (n + 1) → E) ≠ 0 := by
        intro h0
        have hwz : w = 0 := Subtype.ext h0
        have hez : ε v = 0 := by
          have := congrArg puncE hwz
          simpa [w] using this
        exact hv (ε.injective (hez.trans (map_zero ε).symm))
      have hsucc : ∀ i : Fin n, (w : Fin (n + 1) → E) (j.succAbove i) = (ε v : Fin n → E) i :=
        fun i ↦ congrFun (congrArg Subtype.val (puncE.apply_symm_apply (ε v))) i
      have hsplit := hammingDist_succAbove_add j (w : Fin (n + 1) → E) 0
      have hj0 : (w : Fin (n + 1) → E) j = 0 := hv_ker
      simp only [Pi.zero_apply, ne_eq, hj0, not_true_eq_false, ↓reduceIte, zero_add] at hsplit
      have heq_dist : hammingDist (w : Fin (n + 1) → E) 0 =
          hammingDist (ε v : Fin n → E) 0 := by
        rw [hsplit]
        congr 1
        ext i
        exact hsucc i
      have hadd := hammingDist_encode_add_foldNumber ε (lam := v) (μ := 0) (by simpa using hv)
      simp only [sub_zero, map_zero, ZeroMemClass.coe_zero] at hadd
      rw [mem_fatPoints_iff] at hfat
      have hd_v : hammingDist (ε v : Fin n → E) 0 = d := by omega
      have hd_w : d + 1 ≤ hammingDist (w : Fin (n + 1) → E) 0 := by
        rw [← hC'.hammingMinDist_eq]
        exact Set.hammingMinDist_le w.2 C'.zero_mem hw0
      omega
    have hdim_ge : k * Module.finrank F E - Module.finrank F E ≤
        Module.finrank F (LinearMap.ker ρ) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker ρ
      have hrg : Module.finrank F (LinearMap.range ρ) ≤ Module.finrank F E :=
        Submodule.finrank_le _
      rw [Module.finrank_pi, Fintype.card_fin] at hrk
      omega
    obtain ⟨W, hW_le, hW_dim⟩ := exists_submodule_le_finrank_eq hdim_ge
    refine ⟨W.projectivization, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply, hW_dim]
    refine hΛ'_disj.mono_left ?_
    intro P hP
    induction P using Projectivization.ind with | h v hv =>
    exact (Submodule.mk_mem_projectivization_iff ρ.ker hv).mpr
      (hW_le ((Submodule.mk_mem_projectivization_iff W hv).mp hP))
  · rintro ⟨Λ, hdim, hdisj⟩
    obtain ⟨C', _, hC', hpunc, _⟩ :=
      exists_faithful_additiveExtension_of_disjoint_flat hC ε Λ hdim hdisj
    rw [punctureLast_def] at hpunc
    exact ⟨C', hC', isExtensionOf_iff.mpr ⟨Fin.last n, hpunc⟩⟩

/-- Three-way characterization of additive maximality (`cor:addmax`): an additive
$(n, k, d)_{q^m/q}$-code `C` is additively maximal iff every $(km - m - 1)$-flat meets `fatPoints`
iff no $(m - 1)$-flat can be adjoined to its projective system `projSystem b ε` to yield the
projective system of an additive $(n + 1, k, d + 1)_{q^m/q}$-code. -/
theorem isAdditivelyMaximal_tfae {F E : Type*} [Field F] [Field E] [Algebra F E] [DecidableEq E]
    {n k d m : ℕ} {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n k d C)
    (ε : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C) (b : Module.Basis (Fin m) F E) :
    [ IsAdditivelyMaximal F E n k d C,
      ∀ Λ : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F),
        Module.finrank F Λ.submodule = k * Module.finrank F E - Module.finrank F E →
          ((Λ : Set (ℙ F (Fin (k * Module.finrank F E) → F))) ∩
            fatPoints (dualSystem ε) d).Nonempty,
      ¬ ∃ (σ : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F))
          (C' : Submodule F (Fin (n + 1) → E))
          (ε' : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C'),
          Module.finrank F σ.submodule = Module.finrank F E ∧
            IsAdditiveCode F E (n + 1) k (d + 1) C' ∧
            Fin.snoc (projSystem b ε) σ = projSystem b ε' ].TFAE := by
  have _ : Finite F := hC.finite_left
  have _ : Finite E := hC.finite_right
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hm : m = Module.finrank F E := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have h12 : IsAdditivelyMaximal F E n k d C ↔
      ∀ Λ : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F),
        Module.finrank F Λ.submodule = k * Module.finrank F E - Module.finrank F E →
          ((Λ : Set (ℙ F (Fin (k * Module.finrank F E) → F))) ∩
            fatPoints (dualSystem ε) d).Nonempty := by
    rw [isAdditivelyMaximal_iff, and_iff_right hC,
      isAdditivelyExtendable_iff_exists_disjoint_flat hC ε]
    push Not
    refine forall_congr' fun Λ ↦ imp_congr_right fun _ ↦ ?_
    exact Set.not_disjoint_iff_nonempty_inter
  have h23 : (∀ Λ : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F),
      Module.finrank F Λ.submodule = k * Module.finrank F E - Module.finrank F E →
        ((Λ : Set (ℙ F (Fin (k * Module.finrank F E) → F))) ∩
          fatPoints (dualSystem ε) d).Nonempty) ↔
      ¬ ∃ (σ : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F))
          (C' : Submodule F (Fin (n + 1) → E))
          (ε' : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C'),
          Module.finrank F σ.submodule = Module.finrank F E ∧
            IsAdditiveCode F E (n + 1) k (d + 1) C' ∧
            Fin.snoc (projSystem b ε) σ = projSystem b ε' := by
    rw [not_exists]
    constructor
    · intro h Λ
      rintro ⟨C', ε', hσ, hC', hsnoc⟩
      have hcoord_last : coordFlat b ε' (Fin.last n) = Λ := by
        have h := congrFun hsnoc (Fin.last n)
        simpa [Fin.snoc_last] using h.symm
      have hdim_null : Module.finrank F (nullFlat ε' (Fin.last n)).submodule =
          k * Module.finrank F E - Module.finrank F E := by
        have hsum := finrank_coordFlat_add_finrank_nullFlat b ε' (Fin.last n)
        rw [hcoord_last, hσ] at hsum
        omega
      obtain ⟨P, hP_null, hP_fat⟩ := h (nullFlat ε' (Fin.last n)) hdim_null
      have hnull_cast : ∀ j : Fin n, nullFlat ε' j.castSucc = nullFlat ε j := by
        intro j
        apply Projectivization.Subspace.submodule.injective
        rw [submodule_nullFlat_eq_orthogonal_coordFlat b ε' j.castSucc,
          submodule_nullFlat_eq_orthogonal_coordFlat b ε j]
        have hcf : coordFlat b ε' j.castSucc = coordFlat b ε j := by
          have h := congrFun hsnoc j.castSucc
          simpa [Fin.snoc_castSucc] using h.symm
        rw [hcf]
      have hfold_le : foldNumber (dualSystem ε') P ≤ n - d := by
        simpa using foldNumber_le_sub_dist hC' ε' P
      have hfold_ge : foldNumber (dualSystem ε) P + 1 ≤ foldNumber (dualSystem ε') P := by
        classical
        rw [foldNumber_eq_card_filter, foldNumber_eq_card_filter]
        let s : Finset (Fin n) := Finset.univ.filter fun j ↦ P ∈ dualSystem ε j
        let s' : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ P ∈ dualSystem ε' j
        have himg : insert (Fin.last n) (s.image Fin.castSucc) ⊆ s' := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, dualSystem_apply, s, s'] at hr ⊢
          rcases hr with rfl | ⟨j, hj, rfl⟩
          · exact hP_null
          · rw [hnull_cast j]; exact hj
        have hnot : Fin.last n ∉ s.image Fin.castSucc := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro j _
          exact Fin.castSucc_ne_last j
        calc
          s.card + 1 = (s.image Fin.castSucc).card + 1 := by
            rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
          _ = (insert (Fin.last n) (s.image Fin.castSucc)).card :=
            (Finset.card_insert_of_notMem hnot).symm
          _ ≤ s'.card := Finset.card_le_card himg
      rw [mem_fatPoints_iff] at hP_fat
      omega
    · intro h Λ hdim
      by_contra hnone
      have hdisj : Disjoint (Λ : Set (ℙ F (Fin (k * Module.finrank F E) → F)))
          (fatPoints (dualSystem ε) d) :=
        Set.not_nonempty_iff_eq_empty.mp hnone |> Set.disjoint_iff_inter_eq_empty.mpr
      obtain ⟨C', ε', hC', _, _, hcoord, hnull_last, _, _⟩ :=
        exists_faithful_additiveExtension_of_disjoint_flat hC ε Λ hdim hdisj
      let σ := coordFlat b ε' (Fin.last n)
      have hσ_dim : Module.finrank F σ.submodule = Module.finrank F E := by
        have hsum := finrank_coordFlat_add_finrank_nullFlat b ε' (Fin.last n)
        rw [hnull_last, hdim] at hsum
        have hm_le : Module.finrank F E ≤ k * Module.finrank F E :=
          Nat.le_mul_of_pos_left _ hC.one_le_k
        dsimp only [σ]
        omega
      have hsnoc : Fin.snoc (projSystem b ε) σ = projSystem b ε' := by
        ext r P
        cases r using Fin.lastCases with
        | last => simp [σ, Fin.snoc_last]
        | cast j =>
          have hcf : coordFlat b ε' j.castSucc = coordFlat b ε j := by
            apply Projectivization.Subspace.submodule.injective
            rw [submodule_coordFlat, submodule_coordFlat, coordMatrix_def, coordMatrix_def,
              hcoord j]
          simp [Fin.snoc_castSucc, hcf]
      exact h σ ⟨C', ε', hσ_dim, hC', hsnoc⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Necessary condition for extendability (`prop:mflat`): if an additive $(n, k, d)_{q^m/q}$-code
is extendable, then `fatPoints (dualSystem ε) d` contains no $m$-flat of $\Pi$ (i.e., no subspace
of vector dimension `m + 1`). -/
theorem not_mFlat_subset_fatPoints_of_isExtendable {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C)
    (ε : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C)
    (hex : IsExtendable (Fintype.card E) n k d (C : Set (Fin n → E)))
    (M : Projectivization.Subspace F (Fin (k * Module.finrank F E) → F))
    (hM : Module.finrank F M.submodule = Module.finrank F E + 1) :
    ¬ (M : Set (ℙ F (Fin (k * Module.finrank F E) → F))) ⊆ fatPoints (dualSystem ε) d := by
  classical
  have _ : Finite F := hC.finite_left
  let _ : Fintype F := Fintype.ofFinite F
  let m := Module.finrank F E
  let V := Fin (k * m) → F
  obtain ⟨T, hTcard, hTtrans⟩ := hex.exists_transversal_ncard_eq hC ε
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite T := Subtype.finite
  let _ : Fintype T := Fintype.ofFinite T
  have _ : Finite (V ⧸ M.submodule) := Module.finite_of_finite F
  let _ : Fintype (V ⧸ M.submodule) := Fintype.ofFinite (V ⧸ M.submodule)
  have hm1_le : m + 1 ≤ k * m := by
    have hle : Module.finrank F M.submodule ≤ Module.finrank F V := Submodule.finrank_le M.submodule
    simpa [V, Module.finrank_pi, hM] using hle
  have hsum : Module.finrank F (V ⧸ M.submodule) + Module.finrank F M.submodule = k * m := by
    simpa [V, Module.finrank_pi] using Submodule.finrank_quotient_add_finrank M.submodule
  have hdimQ : Module.finrank F (V ⧸ M.submodule) = k * m - (m + 1) := by omega
  have hcardQ : Fintype.card (V ⧸ M.submodule) = Nat.card F ^ (k * m - (m + 1)) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := V ⧸ M.submodule),
      hdimQ]
  have hcardT : Fintype.card T = Nat.card F ^ (k * m - m) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hTcard]
  have hlt : Fintype.card (V ⧸ M.submodule) < Fintype.card T := by
    rw [hcardQ, hcardT]
    have hpow_lt : k * m - (m + 1) < k * m - m := by omega
    exact Nat.pow_lt_pow_right Finite.one_lt_card hpow_lt
  obtain ⟨x, y, hne, hmk⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun z : T ↦ M.submodule.mkQ z.1) hlt
  have hxy : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
  have hsub : x.1 - y.1 ∈ M.submodule := by
    rw [← Submodule.ker_mkQ M.submodule, LinearMap.mem_ker, map_sub, hmk, sub_self]
  have hP_mem : Projectivization.mk F (x.1 - y.1) (sub_ne_zero.mpr hxy) ∈ M :=
    (Projectivization.Subspace.mem_submodule_iff M (sub_ne_zero.mpr hxy)).mp hsub
  have hP_dir : Projectivization.mk F (x.1 - y.1) (sub_ne_zero.mpr hxy) ∈
      Projectivization.affineDirectionSet F T :=
    ⟨x.1, x.2, y.1, y.2, sub_ne_zero.mpr hxy, rfl⟩
  intro hsub_fat
  exact (Set.disjoint_left.mp (isTransversal_iff.mp hTtrans)) hP_dir (hsub_fat hP_mem)

end AdditiveExtensions

end Papers.arxiv_2607_22297
