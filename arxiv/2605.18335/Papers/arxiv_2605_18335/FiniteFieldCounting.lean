module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Second-Order
   Expected Maximum-Load Bounds for Binary Linear Hashing", arXiv:2605.18335,
   https://arxiv.org/abs/2605.18335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2605_18335.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Uniform
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite-Field Linear Algebra and Subspace Counting over `𝔽₂`

This module provides the elementary counting and pushforward results over `𝔽₂ = ZMod 2` used across
the fixed-bucket and exponential-potential arguments of `arXiv:2605.18335`:

- Exact subspace cardinalities (`natCard_eq_two_pow_finrank`).
- Pushforward uniformity of `uniformLinearMap` under evaluation on linearly independent tuples
  (`uniformLinearMap_map_eval_linearIndependent`, `prob_eval_eq_of_linearIndependent`) and under
  restriction along injective linear maps (`uniformLinearMap_map_comp_injective`).
- Exact counts of linearly independent tuples, injective linear maps, surjective linear maps,
  subspaces of fixed dimension, and linear maps of fixed rank (`prob_rank_eq_of_uniformLinearMap`),
  as well as Lemma 9 (`lem:rank-deficiency`, `prob_not_surjective_le`).
- Exact bijections and law identities for partial subspace flags `SubspaceFlag U k`:
  the kernel law of a uniformly random surjective map matches the final subspace of a uniformly
  random flag (`uniformSurjectiveLinearMap_map_ker_eq_uniformFlag_map_last`), and one-step flag
  extensions correspond bijectively to nonzero cosets in `(𝔽₂^U ⧸ W)` (`stepExtensionEquiv`,
  `natCard_flag_suffix`).
-/

public section

namespace Papers.arxiv_2605_18335

open scoped BigOperators ENNReal

/-! ### Subspace cardinality and tuple independence -/

/-- Any finite-dimensional `𝔽₂`-vector space `M` has cardinality `2 ^ finrank 𝔽₂ M`. -/
theorem natCard_eq_two_pow_finrank {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] :
    Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
  let b := Module.finBasis (ZMod 2) M
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Appending a vector `w` to an `r`-tuple `u` preserves `𝔽₂`-linear independence if and only if
`u` is linearly independent and `w ∉ span (range u)`. -/
theorem linearIndependent_snoc_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {r : ℕ} (u : Fin r → V) (w : V) :
    LinearIndependent (ZMod 2) (Fin.snoc u w) ↔
      LinearIndependent (ZMod 2) u ∧ w ∉ Submodule.span (ZMod 2) (Set.range u) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hcomp : u = Fin.snoc u w ∘ Fin.castSucc := by
        ext i; simp
      rw [hcomp]
      exact h.comp Fin.castSucc (Fin.castSucc_injective r)
    · intro hw
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw
      obtain ⟨c, hc⟩ := hw
      have hc' : ∑ i : Fin r, c i • u i = w := by
        simpa [Finsupp.sum_fintype] using hc
      have hrel := Fintype.linearIndependent_iff.mp h
      let d : Fin (r + 1) → ZMod 2 := Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ c i) (-1)
      have hsum : ∑ j : Fin (r + 1), d j • (Fin.snoc (α := fun _ ↦ V) u w j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [d, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul]
        rw [hc', add_neg_cancel]
      have hlast : d (Fin.last r) = 0 := hrel d hsum (Fin.last r)
      simp [d] at hlast
  · rintro ⟨hu, hw⟩
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
    have hlast : c (Fin.last r) = 0 := by
      by_contra hne
      apply hw
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ -(c (Fin.last r))⁻¹ * c i.castSucc), ?_⟩
      rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul (ZMod 2) (u i))]
      have h1 : c (Fin.last r) • w = -(∑ i : Fin r, c i.castSucc • u i) :=
        eq_neg_of_add_eq_zero_right hsum
      calc ∑ i : Fin r,
            ((Finsupp.equivFunOnFinite.symm
              fun i ↦ -(c (Fin.last r))⁻¹ * c i.castSucc) i) • u i
          = ∑ i : Fin r, (-(c (Fin.last r))⁻¹ * c i.castSucc) • u i := by rfl
        _ = (-(c (Fin.last r))⁻¹) • ∑ i : Fin r, c i.castSucc • u i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_smul]
        _ = (c (Fin.last r))⁻¹ • (-(∑ i : Fin r, c i.castSucc • u i)) := by
            rw [neg_smul, smul_neg]
        _ = (c (Fin.last r))⁻¹ • (c (Fin.last r) • w) := by rw [h1]
        _ = w := inv_smul_smul₀ hne w
    rw [hlast, zero_smul, add_zero] at hsum
    have hinit := Fintype.linearIndependent_iff.mp hu (fun i ↦ c i.castSucc) hsum
    intro j
    refine Fin.lastCases hlast (fun i ↦ hinit i) j

/-! ### Pushforward uniformity of `uniformLinearMap` -/

/-- Evaluating a uniformly random linear map `h : 𝔽₂^d → 𝔽₂^ℓ` on a fixed linearly independent
`a`-tuple yields an independent uniform `a`-tuple in `𝔽₂^ℓ`. -/
theorem uniformLinearMap_map_eval_linearIndependent {d ℓ a : ℕ}
    {v : Fin a → (Fin d → ZMod 2)} (hv : LinearIndependent (ZMod 2) v) :
    (uniformLinearMap d ℓ).map (fun h i ↦ h (v i)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin a → Fin ℓ → ZMod 2) := by
  let evalHom : Matrix (Fin ℓ) (Fin d) (ZMod 2) →+ (Fin a → Fin ℓ → ZMod 2) :=
    { toFun := fun A i ↦ Matrix.toLin' A (v i)
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp }
  have hsurj : Function.Surjective evalHom := by
    let T : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := Fintype.linearCombination (ZMod 2) v
    have hker : LinearMap.ker T = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact funext (Fintype.linearIndependent_iff.mp hv c hc)
    obtain ⟨L, hLT⟩ := LinearMap.exists_leftInverse_of_injective T hker
    intro w
    let W : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) := Fintype.linearCombination (ZMod 2) w
    refine ⟨Matrix.toLin'.symm (W.comp L), ?_⟩
    ext i j
    change Matrix.toLin' (Matrix.toLin'.symm (W.comp L)) (v i) j = w i j
    rw [LinearEquiv.apply_symm_apply]
    have hv_eq : v i = T (Pi.single i 1) := by
      simp [T, Fintype.linearCombination_apply]
    have hL : L (v i) = Pi.single i 1 := by
      rw [hv_eq]
      exact LinearMap.congr_fun hLT (Pi.single i 1)
    simp only [LinearMap.comp_apply, hL, W, Fintype.linearCombination_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [uniformLinearMap_eq_map_toLin', PMF.map_comp]
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom evalHom hsurj

/-- A uniformly random linear map `h : 𝔽₂^d → 𝔽₂^ℓ` maps a fixed linearly independent `a`-tuple
simultaneously to a prescribed bin `y ∈ 𝔽₂^ℓ` with probability `2^{-(ℓ * a)}`. -/
theorem prob_eval_eq_of_linearIndependent {d ℓ a : ℕ}
    {v : Fin a → (Fin d → ZMod 2)} (hv : LinearIndependent (ZMod 2) v) (y : Fin ℓ → ZMod 2) :
    ((uniformLinearMap d ℓ).toOuterMeasure {h | ∀ i : Fin a, h (v i) = y}).toReal =
      ((2 : ℝ) ^ (ℓ * a))⁻¹ := by
  have hev : {h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) | ∀ i : Fin a, h (v i) = y} =
      (fun h i ↦ h (v i)) ⁻¹' {fun _ : Fin a ↦ y} := by
    ext h
    simp [funext_iff]
  rw [hev, ← PMF.toOuterMeasure_map_apply, uniformLinearMap_map_eval_linearIndependent hv]
  have hcard : Fintype.card (Fin a → Fin ℓ → ZMod 2) = 2 ^ (ℓ * a) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (Finset.univ.filter
      (fun w : Fin a → Fin ℓ → ZMod 2 ↦ w ∈ ({fun _ : Fin a ↦ y} : Set _))) =
      {fun _ : Fin a ↦ y} := by
    ext w
    simp
  rw [hfilt, Finset.card_singleton, hcard, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]

/-- Restricting a uniformly random linear map `H : 𝔽₂^U → 𝔽₂^ℓ` along any injective linear map
`f : 𝔽₂^u → 𝔽₂^U` yields a uniformly random linear map `𝔽₂^u → 𝔽₂^ℓ`. -/
theorem uniformLinearMap_map_comp_injective {u U ℓ : ℕ}
    (f : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin U → ZMod 2)) (hf : Function.Injective f) :
    (uniformLinearMap U ℓ).map (fun H ↦ H.comp f) = uniformLinearMap u ℓ := by
  let compMat : Matrix (Fin ℓ) (Fin U) (ZMod 2) →+ Matrix (Fin ℓ) (Fin u) (ZMod 2) :=
    { toFun := fun A ↦ Matrix.toLin'.symm ((Matrix.toLin' A).comp f)
      map_zero' := by simp
      map_add' := fun A B ↦ by
        rw [map_add, LinearMap.add_comp, map_add] }
  have hsurj : Function.Surjective compMat := by
    obtain ⟨L, hLf⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
    intro B
    refine ⟨Matrix.toLin'.symm ((Matrix.toLin' B).comp L), ?_⟩
    simp only [compMat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply]
    have hcomp : ((Matrix.toLin' B).comp L).comp f = Matrix.toLin' B := by
      rw [LinearMap.comp_assoc, hLf, LinearMap.comp_id]
    rw [hcomp, LinearEquiv.symm_apply_apply]
  have hlaw := Cslib.Probability.PMF.uniformOfFintype_map_addHom compMat hsurj
  have hmap := congrArg (PMF.map Matrix.toLin') hlaw
  simp only [PMF.map_comp] at hmap
  have hfun : (Matrix.toLin' ∘ compMat) = ((fun H ↦ H.comp f) ∘ Matrix.toLin') := by
    ext A x j
    simp [compMat]
  rw [hfun, ← PMF.map_comp, ← uniformLinearMap_eq_map_toLin',
    ← uniformLinearMap_eq_map_toLin'] at hmap
  exact hmap

/-! ### Exact counting of independent tuples, surjective maps, subspaces, and rank -/

private lemma sigma_subtype_eq_const {α β : Type*} {P : α → Prop}
    {Q : Subtype P → β → Prop}
    {a₁ a₂ : α} {ha₁ : P a₁} {ha₂ : P a₂} (ha : a₁ = a₂)
    {b₁ b₂ : β} {hb₁ : Q ⟨a₁, ha₁⟩ b₁} {hb₂ : Q ⟨a₂, ha₂⟩ b₂} (hb : b₁ = b₂) :
    (⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ : Σ a : Subtype P, Subtype (Q a)) = ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := by
  subst ha
  subst hb
  rfl

/-- Exact count of ordered linearly independent `r`-tuples in a finite-dimensional
`𝔽₂`-vector space `V`: `∏_{i=0}^{r-1} (2^{\dim V} - 2^i)`. -/
theorem natCard_linearIndependent_tuples {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (r : ℕ) :
    Nat.card {v : Fin r → V // LinearIndependent (ZMod 2) v} =
      ∏ i ∈ Finset.range r, (2 ^ Module.finrank (ZMod 2) V - 2 ^ i) := by
  induction r with
  | zero =>
    rw [Finset.prod_range_zero]
    let _ : Unique {v : Fin 0 → V // LinearIndependent (ZMod 2) v} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    exact Nat.card_unique
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih]
    let toF : {v : Fin (r + 1) → V // LinearIndependent (ZMod 2) v} →
        Σ u : {u : Fin r → V // LinearIndependent (ZMod 2) u},
          {w : V // w ∉ Submodule.span (ZMod 2) (Set.range u.val)} :=
      fun v ↦
        let u := Fin.init v.val
        let w := v.val (Fin.last r)
        have hsnoc : Fin.snoc u w = v.val := Fin.snoc_init_self v.val
        have h := (linearIndependent_snoc_iff u w).mp (hsnoc.symm ▸ v.property)
        ⟨⟨u, h.1⟩, ⟨w, h.2⟩⟩
    let invF : (Σ u : {u : Fin r → V // LinearIndependent (ZMod 2) u},
          {w : V // w ∉ Submodule.span (ZMod 2) (Set.range u.val)}) →
        {v : Fin (r + 1) → V // LinearIndependent (ZMod 2) v} :=
      fun ⟨u, w⟩ ↦
        ⟨Fin.snoc u.val w.val, (linearIndependent_snoc_iff u.val w.val).mpr
          ⟨u.property, w.property⟩⟩
    let e : {v : Fin (r + 1) → V // LinearIndependent (ZMod 2) v} ≃
        Σ u : {u : Fin r → V // LinearIndependent (ZMod 2) u},
          {w : V // w ∉ Submodule.span (ZMod 2) (Set.range u.val)} :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦ by
          dsimp only [toF, invF]
          exact sigma_subtype_eq_const
            (Q := fun (u : {u : Fin r → V // LinearIndependent (ZMod 2) u}) (w : V) ↦
              w ∉ Submodule.span (ZMod 2) (Set.range u.val))
            (Fin.init_snoc (α := fun _ ↦ V) w u) (Fin.snoc_last (α := fun _ ↦ V) w u) }
    have _ : Finite V := Module.finite_of_finite (ZMod 2)
    have _ : Finite {u : Fin r → V // LinearIndependent (ZMod 2) u} :=
      Finite.of_injective Subtype.val Subtype.val_injective
    have _ : ∀ u : {u : Fin r → V // LinearIndependent (ZMod 2) u},
        Finite {w : V // w ∉ Submodule.span (ZMod 2) (Set.range u.val)} :=
      fun _ ↦ Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Fintype {u : Fin r → V // LinearIndependent (ZMod 2) u} := Fintype.ofFinite _
    have hfiber : ∀ u : {u : Fin r → V // LinearIndependent (ZMod 2) u},
        Nat.card {w : V // w ∉ Submodule.span (ZMod 2) (Set.range u.val)} =
          2 ^ Module.finrank (ZMod 2) V - 2 ^ r := by
      intro u
      classical
      let _ : Fintype V := Fintype.ofFinite V
      set W := Submodule.span (ZMod 2) (Set.range u.val)
      have hcardV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
        rw [← Nat.card_eq_fintype_card]
        exact natCard_eq_two_pow_finrank
      have hcardW : Nat.card W = 2 ^ r := by
        rw [natCard_eq_two_pow_finrank, finrank_span_eq_card u.property, Fintype.card_fin]
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun w ↦ w ∈ W)
      have hfiltW : (Finset.univ.filter (fun w : V ↦ w ∈ W)).card = 2 ^ r := by
        rw [← hcardW, Nat.card_eq_fintype_card]
        exact (Fintype.card_subtype (fun w : V ↦ w ∈ W)).symm
      have hfiltC : (Finset.univ.filter (fun w : V ↦ w ∉ W)).card =
          Nat.card {w : V // w ∉ W} := by
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_subtype (fun w : V ↦ w ∉ W)).symm
      rw [Finset.card_univ, hcardV, hfiltW, hfiltC] at hsum
      omega
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- Exact count of injective `𝔽₂`-linear maps `𝔽₂^r → V`. -/
theorem natCard_injective_linearMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (r : ℕ) :
    Nat.card {f : (Fin r → ZMod 2) →ₗ[ZMod 2] V // Function.Injective f} =
      ∏ i ∈ Finset.range r, (2 ^ Module.finrank (ZMod 2) V - 2 ^ i) := by
  let b := Pi.basisFun (ZMod 2) (Fin r)
  let e : {f : (Fin r → ZMod 2) →ₗ[ZMod 2] V // Function.Injective f} ≃
      {v : Fin r → V // LinearIndependent (ZMod 2) v} :=
    { toFun := fun f ↦ ⟨fun i ↦ f.val (b i),
        b.linearIndependent.map' f.val (LinearMap.ker_eq_bot.mpr f.property)⟩
      invFun := fun v ↦ ⟨b.constr (ZMod 2) v.val, by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        have hsum : ∑ i : Fin r, c i • v.val i = 0 := by
          simpa [b, Module.Basis.constr_apply_fintype] using hc
        exact funext (Fintype.linearIndependent_iff.mp v.property c hsum)⟩
      left_inv := fun f ↦ Subtype.ext (b.ext fun i ↦ by simp)
      right_inv := fun v ↦ Subtype.ext (funext fun i ↦ by simp) }
  rw [Nat.card_congr e, natCard_linearIndependent_tuples]

/-- A binary matrix linear map `A.toLin'` is surjective if and only if its transpose
`A.transpose.toLin'` is injective. -/
theorem surjective_toLin'_iff_injective_transpose {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) (ZMod 2)) :
    Function.Surjective A.toLin' ↔ Function.Injective A.transpose.toLin' := by
  have hsurj : Function.Surjective A.toLin' ↔ A.rank = r := by
    change Function.Surjective A.mulVec ↔ A.rank = r
    simpa using (Matrix.mulVec_surjective_iff_rank_eq_card (M := A))
  have hinj : Function.Injective A.transpose.toLin' ↔ A.transpose.rank = r := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker A.transpose.toLin'
    rw [Module.finrank_fin_fun] at hrk
    have hmat : A.transpose.rank = Module.finrank (ZMod 2) (LinearMap.range A.transpose.toLin') :=
      rfl
    rw [← hmat] at hrk
    omega
  rw [hsurj, hinj, Matrix.rank_transpose]

/-- Exact count of surjective `𝔽₂`-linear maps `𝔽₂^d → 𝔽₂^r`:
`∏_{i=0}^{r-1} (2^d - 2^i)`. -/
theorem natCard_surjective_linearMap (d r : ℕ) :
    Nat.card {f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) // Function.Surjective f} =
      ∏ i ∈ Finset.range r, (2 ^ d - 2 ^ i) := by
  let e : {f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) // Function.Surjective f} ≃
      {g : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) // Function.Injective g} :=
    { toFun := fun f ↦ ⟨(Matrix.toLin'.symm f.val).transpose.toLin',
        (surjective_toLin'_iff_injective_transpose (Matrix.toLin'.symm f.val)).mp
          (by simpa using f.property)⟩
      invFun := fun g ↦ ⟨(Matrix.toLin'.symm g.val).transpose.toLin',
        (surjective_toLin'_iff_injective_transpose _).mpr
          (by simpa [Matrix.transpose_transpose] using g.property)⟩
      left_inv := fun f ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr e, natCard_injective_linearMap, Module.finrank_fin_fun]

/-- Exact count of surjective `𝔽₂`-linear maps `𝔽₂^d → W` onto any finite-dimensional
`𝔽₂`-space `W`. -/
theorem natCard_surjective_linearMap_to {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Module.Finite (ZMod 2) W] (d : ℕ) :
    Nat.card {f : (Fin d → ZMod 2) →ₗ[ZMod 2] W // Function.Surjective f} =
      ∏ i ∈ Finset.range (Module.finrank (ZMod 2) W), (2 ^ d - 2 ^ i) := by
  let b := Module.finBasis (ZMod 2) W
  let eW : W ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) W) → ZMod 2) := b.equivFun
  let e : {f : (Fin d → ZMod 2) →ₗ[ZMod 2] W // Function.Surjective f} ≃
      {g : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) W) → ZMod 2) //
        Function.Surjective g} :=
    { toFun := fun f ↦ ⟨eW.toLinearMap.comp f.val, eW.surjective.comp f.property⟩
      invFun := fun g ↦ ⟨eW.symm.toLinearMap.comp g.val, eW.symm.surjective.comp g.property⟩
      left_inv := fun f ↦ Subtype.ext (by ext x; simp)
      right_inv := fun g ↦ Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr e, natCard_surjective_linearMap]

/-- **Lemma 9 (`lem:rank-deficiency`)**: A uniformly random linear map `H : 𝔽₂^U → 𝔽₂^ℓ` fails to
be surjective with probability at most `2^{ℓ - U}`. -/
theorem prob_not_surjective_le (U ℓ : ℕ) :
    ((uniformLinearMap U ℓ).toOuterMeasure {H | ¬ Function.Surjective H}).toReal ≤
      (2 : ℝ) ^ ((ℓ : ℤ) - (U : ℤ)) := by
  classical
  by_cases hℓU : ℓ ≤ U
  · have hcompl :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (uniformLinearMap U ℓ)
        {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) | Function.Surjective H}
    have hsurj_prob :
        ((uniformLinearMap U ℓ).toOuterMeasure {H | Function.Surjective H}).toReal =
          ∏ j ∈ Finset.range ℓ, (1 - (2 : ℝ) ^ ((j : ℤ) - (U : ℤ))) := by
      have hcard_surj :
          (Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin U) (ZMod 2) ↦
            Function.Surjective A.toLin')).card = ∏ j ∈ Finset.range ℓ, (2 ^ U - 2 ^ j) := by
        rw [← natCard_surjective_linearMap U ℓ]
        let e : {A : Matrix (Fin ℓ) (Fin U) (ZMod 2) // Function.Surjective A.toLin'} ≃
            {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) // Function.Surjective H} :=
          { toFun := fun A ↦ ⟨A.val.toLin', A.property⟩
            invFun := fun H ↦ ⟨Matrix.toLin'.symm H.val, by simpa using H.property⟩
            left_inv := fun A ↦ Subtype.ext (by simp)
            right_inv := fun H ↦ Subtype.ext (by simp) }
        rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcard_mat : Fintype.card (Matrix (Fin ℓ) (Fin U) (ZMod 2)) = 2 ^ (ℓ * U) := by
        change Fintype.card (Fin ℓ → Fin U → ZMod 2) = 2 ^ (ℓ * U)
        rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm]
      rw [uniformLinearMap_eq_map_toLin', PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hfilt : (Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin U) (ZMod 2) ↦
          A ∈ (Matrix.toLin' ⁻¹' {H | Function.Surjective H}))) =
          Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin U) (ZMod 2) ↦
            Function.Surjective A.toLin') := by
        ext A; simp
      rw [hfilt, hcard_surj, hcard_mat, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : ((2 : ℝ) ^ (ℓ * U)) = ∏ _j ∈ Finset.range ℓ, (2 : ℝ) ^ U := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjU : j ≤ U := by
        have := Finset.mem_range.mp hj
        omega
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hjU), Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, sub_div, div_self (by positivity : (2 : ℝ) ^ U ≠ 0),
        ← zpow_natCast (2 : ℝ) j, ← zpow_natCast (2 : ℝ) U, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hprod_lb := one_sub_sum_le_prod_one_sub (Finset.range ℓ)
      (f := fun j ↦ (2 : ℝ) ^ ((j : ℤ) - (U : ℤ)))
      (fun _ _ ↦ by positivity)
      (fun j hj ↦ by
        have hjU : (j : ℤ) - (U : ℤ) ≤ 0 := by
          have := Finset.mem_range.mp hj
          omega
        exact zpow_le_one_of_nonpos₀ (by norm_num) hjU)
    have hsum_ub : ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ ((j : ℤ) - (U : ℤ)) ≤
        (2 : ℝ) ^ ((ℓ : ℤ) - (U : ℤ)) := by
      have hfactor : ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ ((j : ℤ) - (U : ℤ)) =
          (2 : ℝ) ^ (-(U : ℤ)) * ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
      rw [hfactor, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      have hgeom : ((2 : ℝ) ^ ℓ - 1) / (2 - 1) = (2 : ℝ) ^ ℓ - 1 := by ring
      rw [hgeom]
      have hle : (2 : ℝ) ^ (-(U : ℤ)) * ((2 : ℝ) ^ ℓ - 1) ≤ (2 : ℝ) ^ (-(U : ℤ)) * (2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc (2 : ℝ) ^ (-(U : ℤ)) * ((2 : ℝ) ^ ℓ - 1)
          ≤ (2 : ℝ) ^ (-(U : ℤ)) * (2 : ℝ) ^ ℓ := hle
        _ = (2 : ℝ) ^ ((ℓ : ℤ) - (U : ℤ)) := by
            rw [← zpow_natCast (2 : ℝ) ℓ, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
            omega
    have hcompl_eq :
        ({H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) | Function.Surjective H})ᶜ =
          {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) | ¬ Function.Surjective H} := rfl
    rw [hcompl_eq, hsurj_prob] at hcompl
    linarith
  · have hle1 :
        ((uniformLinearMap U ℓ).toOuterMeasure {H | ¬ Function.Surjective H}).toReal ≤ 1 := by
      exact (ENNReal.toReal_le_toReal
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
        (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℤ) - (U : ℤ)) :=
      one_le_zpow₀ (by norm_num) (by omega)
    exact hle1.trans hge1

private lemma sigma_subspace_tuple_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {r : ℕ}
    {W₁ W₂ : Submodule (ZMod 2) V} {hW₁ : Module.finrank (ZMod 2) W₁ = r}
    {hW₂ : Module.finrank (ZMod 2) W₂ = r} (hW : W₁ = W₂)
    {b₁ : Fin r → W₁} {b₂ : Fin r → W₂}
    {hb₁ : LinearIndependent (ZMod 2) b₁} {hb₂ : LinearIndependent (ZMod 2) b₂}
    (hb : ∀ i, (b₁ i).val = (b₂ i).val) :
    (⟨⟨W₁, hW₁⟩, ⟨b₁, hb₁⟩⟩ :
      Σ W : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r},
        {b : Fin r → W.val // LinearIndependent (ZMod 2) b}) = ⟨⟨W₂, hW₂⟩, ⟨b₂, hb₂⟩⟩ := by
  subst hW
  have hbeq : b₁ = b₂ := funext fun i ↦ Subtype.ext (hb i)
  subst hbeq
  rfl

/-- Double-counting identity for `r`-dimensional subspaces of a finite-dimensional `𝔽₂`-space. -/
theorem natCard_subspaces_mul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (r : ℕ) :
    Nat.card {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r} *
      (∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i)) =
        ∏ i ∈ Finset.range r, (2 ^ Module.finrank (ZMod 2) V - 2 ^ i) := by
  let toF : {v : Fin r → V // LinearIndependent (ZMod 2) v} →
      Σ W : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r},
        {b : Fin r → W.val // LinearIndependent (ZMod 2) b} :=
    fun v ↦
      let W := Submodule.span (ZMod 2) (Set.range v.val)
      have hW : Module.finrank (ZMod 2) W = r := by
        rw [finrank_span_eq_card v.property, Fintype.card_fin]
      let b : Fin r → W := fun i ↦ ⟨v.val i, Submodule.subset_span (Set.mem_range_self i)⟩
      have hb : LinearIndependent (ZMod 2) b := by
        refine LinearIndependent.of_comp W.subtype ?_
        simpa [b, Function.comp_def] using v.property
      ⟨⟨W, hW⟩, ⟨b, hb⟩⟩
  let invF : (Σ W : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r},
        {b : Fin r → W.val // LinearIndependent (ZMod 2) b}) →
      {v : Fin r → V // LinearIndependent (ZMod 2) v} :=
    fun ⟨W, b⟩ ↦
      ⟨fun i ↦ (b.val i).val, b.property.map' W.val.subtype (Submodule.ker_subtype W.val)⟩
  let e : {v : Fin r → V // LinearIndependent (ZMod 2) v} ≃
      Σ W : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r},
        {b : Fin r → W.val // LinearIndependent (ZMod 2) b} :=
    { toFun := toF
      invFun := invF
      left_inv := fun v ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun ⟨⟨W, hW⟩, ⟨b, hb⟩⟩ ↦ by
        dsimp only [toF, invF]
        have hspan : Submodule.span (ZMod 2) (Set.range (fun i ↦ (b i).val)) = W := by
          have hle : Submodule.span (ZMod 2) (Set.range (fun i ↦ (b i).val)) ≤ W := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact (b i).property
          refine Submodule.eq_of_le_of_finrank_eq hle ?_
          have hli : LinearIndependent (ZMod 2) (fun i ↦ (b i).val) :=
            hb.map' W.subtype (Submodule.ker_subtype W)
          rw [finrank_span_eq_card hli, Fintype.card_fin, hW]
        exact sigma_subspace_tuple_eq hspan fun _ ↦ rfl }
  have _ : Finite V := Module.finite_of_finite (ZMod 2)
  have _ : Finite {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have _ : ∀ W : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r},
      Finite {b : Fin r → W.val // LinearIndependent (ZMod 2) b} :=
    fun _ ↦ Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r} := Fintype.ofFinite _
  have hfiber : ∀ W : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = r},
      Nat.card {b : Fin r → W.val // LinearIndependent (ZMod 2) b} =
        ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) := by
    intro W
    rw [natCard_linearIndependent_tuples, W.property]
  have hcard := Nat.card_congr e
  rw [natCard_linearIndependent_tuples, Nat.card_sigma] at hcard
  simp_rw [hfiber] at hcard
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hcard
  exact hcard.symm

private lemma sigma_subspace_surj_eq {d ℓ r : ℕ}
    {W₁ W₂ : Submodule (ZMod 2) (Fin ℓ → ZMod 2)} {hW₁ : Module.finrank (ZMod 2) W₁ = r}
    {hW₂ : Module.finrank (ZMod 2) W₂ = r} (hW : W₁ = W₂)
    {f₁ : (Fin d → ZMod 2) →ₗ[ZMod 2] W₁} {f₂ : (Fin d → ZMod 2) →ₗ[ZMod 2] W₂}
    {hf₁ : Function.Surjective f₁} {hf₂ : Function.Surjective f₂}
    (hf : ∀ x, (f₁ x).val = (f₂ x).val) :
    (⟨⟨W₁, hW₁⟩, ⟨f₁, hf₁⟩⟩ :
      Σ W : {W : Submodule (ZMod 2) (Fin ℓ → ZMod 2) // Module.finrank (ZMod 2) W = r},
        {f : (Fin d → ZMod 2) →ₗ[ZMod 2] W.val // Function.Surjective f}) =
      ⟨⟨W₂, hW₂⟩, ⟨f₂, hf₂⟩⟩ := by
  subst hW
  have hfeq : f₁ = f₂ := LinearMap.ext fun x ↦ Subtype.ext (hf x)
  subst hfeq
  rfl

/-- Exact counting identity for `𝔽₂`-linear maps `𝔽₂^d → 𝔽₂^ℓ` of rank `r`. -/
theorem natCard_rank_eq_mul (d ℓ r : ℕ) :
    Nat.card {M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
        Module.finrank (ZMod 2) (LinearMap.range M) = r} *
      (∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i)) =
        (∏ i ∈ Finset.range r, (2 ^ ℓ - 2 ^ i)) *
          (∏ i ∈ Finset.range r, (2 ^ d - 2 ^ i)) := by
  let e : {M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
      Module.finrank (ZMod 2) (LinearMap.range M) = r} ≃
      Σ W : {W : Submodule (ZMod 2) (Fin ℓ → ZMod 2) // Module.finrank (ZMod 2) W = r},
        {f : (Fin d → ZMod 2) →ₗ[ZMod 2] W.val // Function.Surjective f} :=
    { toFun := fun M ↦
        ⟨⟨LinearMap.range M.val, M.property⟩,
          ⟨M.val.rangeRestrict, LinearMap.surjective_rangeRestrict M.val⟩⟩
      invFun := fun ⟨W, f⟩ ↦
        ⟨W.val.subtype.comp f.val, by
          have hrange : LinearMap.range (W.val.subtype.comp f.val) = W.val := by
            rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr f.property, Submodule.map_top,
              Submodule.range_subtype]
          rw [hrange]
          exact W.property⟩
      left_inv := fun M ↦ Subtype.ext (by ext x; rfl)
      right_inv := fun ⟨⟨W, hW⟩, ⟨f, hf⟩⟩ ↦ by
        have hrange : LinearMap.range (W.subtype.comp f) = W := by
          rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hf, Submodule.map_top,
            Submodule.range_subtype]
        dsimp only
        exact sigma_subspace_surj_eq hrange fun _ ↦ rfl }
  have _ : Finite {W : Submodule (ZMod 2) (Fin ℓ → ZMod 2) // Module.finrank (ZMod 2) W = r} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have _ : ∀ W : {W : Submodule (ZMod 2) (Fin ℓ → ZMod 2) // Module.finrank (ZMod 2) W = r},
      Finite {f : (Fin d → ZMod 2) →ₗ[ZMod 2] W.val // Function.Surjective f} := fun W ↦ by
    refine Finite.of_injective (fun f ↦ Matrix.toLin'.symm (W.val.subtype.comp f.val)) ?_
    intro f₁ f₂ h
    refine Subtype.ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
    exact LinearMap.congr_fun (Matrix.toLin'.symm.injective h) x
  let _ : Fintype {W : Submodule (ZMod 2) (Fin ℓ → ZMod 2) // Module.finrank (ZMod 2) W = r} :=
    Fintype.ofFinite _
  have hfiber : ∀ W : {W : Submodule (ZMod 2) (Fin ℓ → ZMod 2) // Module.finrank (ZMod 2) W = r},
      Nat.card {f : (Fin d → ZMod 2) →ₗ[ZMod 2] W.val // Function.Surjective f} =
        ∏ i ∈ Finset.range r, (2 ^ d - 2 ^ i) := by
    intro W
    rw [natCard_surjective_linearMap_to, W.property]
  have hcard : Nat.card {M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
      Module.finrank (ZMod 2) (LinearMap.range M) = r} =
      Nat.card {W : Submodule (ZMod 2) (Fin ℓ → ZMod 2) // Module.finrank (ZMod 2) W = r} *
        (∏ i ∈ Finset.range r, (2 ^ d - 2 ^ i)) := by
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hsub := natCard_subspaces_mul (V := Fin ℓ → ZMod 2) r
  rw [Module.finrank_fin_fun] at hsub
  calc Nat.card {M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
          Module.finrank (ZMod 2) (LinearMap.range M) = r} *
        (∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i))
      = (Nat.card {W : Submodule (ZMod 2) (Fin ℓ → ZMod 2) // Module.finrank (ZMod 2) W = r} *
          (∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i))) *
        (∏ i ∈ Finset.range r, (2 ^ d - 2 ^ i)) := by rw [hcard]; ring
    _ = (∏ i ∈ Finset.range r, (2 ^ ℓ - 2 ^ i)) *
          (∏ i ∈ Finset.range r, (2 ^ d - 2 ^ i)) := by rw [hsub]

/-- Exact rank distribution formula for a uniformly random linear map `M : 𝔽₂^d → 𝔽₂^ℓ`:
for `r ≤ ℓ` and `r ≤ d`,
`Pr[rank(M) = r] = 2^{-(ℓ-r)(d-r)} ∏_{i<r}(1-2^{i-ℓ}) ∏_{i<r}(1-2^{i-d}) / ∏_{i<r}(1-2^{i-r})`. -/
theorem prob_rank_eq_of_uniformLinearMap {d ℓ r : ℕ} (hrℓ : r ≤ ℓ) (hrd : r ≤ d) :
    ((uniformLinearMap d ℓ).toOuterMeasure
      {M | Module.finrank (ZMod 2) (LinearMap.range M) = r}).toReal =
      (2 : ℝ) ^ (-(((ℓ - r) * (d - r) : ℕ) : ℤ)) *
        ((∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ)))) *
         (∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ))))) /
        (∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (r : ℤ)))) := by
  classical
  have hprod_factor : ∀ n : ℕ, r ≤ n →
      ((∏ i ∈ Finset.range r, (2 ^ n - 2 ^ i) : ℕ) : ℝ) =
        (2 : ℝ) ^ (n * r) * ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
    intro n hrn
    rw [Nat.cast_prod]
    have hpow : (2 : ℝ) ^ (n * r) = ∏ _i ∈ Finset.range r, (2 : ℝ) ^ n := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hin), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, mul_sub, mul_one, ← zpow_natCast (2 : ℝ) n, ← zpow_natCast (2 : ℝ) i,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    omega
  have hcard_eq :
      ((uniformLinearMap d ℓ).toOuterMeasure
        {M | Module.finrank (ZMod 2) (LinearMap.range M) = r}).toReal =
        (Nat.card {M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
          Module.finrank (ZMod 2) (LinearMap.range M) = r} : ℝ) / (2 : ℝ) ^ (ℓ * d) := by
    have hcard_mat : Fintype.card (Matrix (Fin ℓ) (Fin d) (ZMod 2)) = 2 ^ (ℓ * d) := by
      change Fintype.card (Fin ℓ → Fin d → ZMod 2) = 2 ^ (ℓ * d)
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul, mul_comm]
    rw [uniformLinearMap_eq_map_toLin', PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hcard_mat, Nat.cast_pow,
      Nat.cast_ofNat]
    congr 1
    let e : {A : Matrix (Fin ℓ) (Fin d) (ZMod 2) //
        Module.finrank (ZMod 2) (LinearMap.range A.toLin') = r} ≃
        {M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
          Module.finrank (ZMod 2) (LinearMap.range M) = r} :=
      { toFun := fun A ↦ ⟨A.val.toLin', A.property⟩
        invFun := fun M ↦ ⟨Matrix.toLin'.symm M.val, by
          rw [LinearEquiv.apply_symm_apply]
          exact M.property⟩
        left_inv := fun A ↦ Subtype.ext (by simp)
        right_inv := fun M ↦ Subtype.ext (by simp) }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext A
    simp
  rw [hcard_eq]
  have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (r : ℤ))) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hir : (i : ℤ) - (r : ℤ) < 0 := by
      have := Finset.mem_range.mp hi
      omega
    have hlt : (2 : ℝ) ^ ((i : ℤ) - (r : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) hir
    linarith
  have hmul_nat := congrArg (Nat.cast (R := ℝ)) (natCard_rank_eq_mul d ℓ r)
  simp only [Nat.cast_mul] at hmul_nat
  rw [hprod_factor r le_rfl, hprod_factor ℓ hrℓ, hprod_factor d hrd] at hmul_nat
  have hden_ne : ((2 : ℝ) ^ (r * r) *
      ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (r : ℤ)))) ≠ 0 := by
    exact mul_ne_zero (by positivity) hden_pos.ne'
  have hcnt :
      (Nat.card {M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
        Module.finrank (ZMod 2) (LinearMap.range M) = r} : ℝ) =
        ((2 : ℝ) ^ (ℓ * r) * ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ)))) *
        ((2 : ℝ) ^ (d * r) * ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)))) /
        ((2 : ℝ) ^ (r * r) * ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (r : ℤ)))) := by
    rw [eq_div_iff hden_ne]
    exact hmul_nat
  rw [hcnt]
  have hexp :
      (2 : ℝ) ^ (ℓ * r) * (2 : ℝ) ^ (d * r) / ((2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (ℓ * d)) =
        (2 : ℝ) ^ (-(((ℓ - r) * (d - r) : ℕ) : ℤ)) := by
    have hz : ((ℓ * r : ℕ) : ℤ) + ((d * r : ℕ) : ℤ) -
        (((r * r : ℕ) : ℤ) + ((ℓ * d : ℕ) : ℤ)) = -(((ℓ - r) * (d - r) : ℕ) : ℤ) := by
      have h1 : ((ℓ - r : ℕ) : ℤ) = (ℓ : ℤ) - (r : ℤ) := Nat.cast_sub hrℓ
      have h2 : ((d - r : ℕ) : ℤ) = (d : ℤ) - (r : ℤ) := Nat.cast_sub hrd
      push_cast
      rw [h1, h2]
      ring
    rw [← zpow_natCast (2 : ℝ) (ℓ * r), ← zpow_natCast (2 : ℝ) (d * r),
      ← zpow_natCast (2 : ℝ) (r * r), ← zpow_natCast (2 : ℝ) (ℓ * d),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), hz]
  have h2pow_ne : (2 : ℝ) ^ (ℓ * d) ≠ 0 := by positivity
  have h2rr_ne : (2 : ℝ) ^ (r * r) ≠ 0 := by positivity
  calc (((2 : ℝ) ^ (ℓ * r) * ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ)))) *
        ((2 : ℝ) ^ (d * r) * ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)))) /
        ((2 : ℝ) ^ (r * r) * ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (r : ℤ))))) /
        (2 : ℝ) ^ (ℓ * d)
      = ((2 : ℝ) ^ (ℓ * r) * (2 : ℝ) ^ (d * r) / ((2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (ℓ * d))) *
        ((∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ)))) *
         (∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ))))) /
        (∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (r : ℤ)))) := by
        field_simp [hden_pos.ne', h2pow_ne, h2rr_ne]
    _ = _ := by rw [hexp]

/-! ### Flag bijections and kernel-law equality -/

private lemma finrank_map_mkQ_eq_one {U : ℕ}
    {W W' : Submodule (ZMod 2) (Fin U → ZMod 2)} (hle : W ≤ W')
    (hdim : Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1) :
    Module.finrank (ZMod 2) (W'.map W.mkQ) = 1 := by
  have hker : LinearMap.ker (W.mkQ.domRestrict W') = W.comap W'.subtype := by
    ext ⟨x, hx⟩
    simp [Submodule.mkQ_apply]
  have hrange : LinearMap.range (W.mkQ.domRestrict W') = W'.map W.mkQ := by
    ext q
    simp [Submodule.mem_map]
  have hrk := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict W')
  rw [hrange, hker] at hrk
  have hcomap : Module.finrank (ZMod 2) (W.comap W'.subtype) = Module.finrank (ZMod 2) W := by
    let e : W ≃ₗ[ZMod 2] W.comap W'.subtype :=
      { toFun := fun x ↦ ⟨⟨x.val, hle x.property⟩, x.property⟩
        invFun := fun y ↦ ⟨y.val.val, y.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq.symm
  rw [hcomap, hdim] at hrk
  omega

private lemma exists_nonzero_mem_map_mkQ {U : ℕ}
    {W W' : Submodule (ZMod 2) (Fin U → ZMod 2)} (hle : W ≤ W')
    (hdim : Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1) :
    ∃ w : (Fin U → ZMod 2) ⧸ W, w ∈ W'.map W.mkQ ∧ w ≠ 0 := by
  have hdim1 := finrank_map_mkQ_eq_one hle hdim
  have hne : (W'.map W.mkQ) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim1
    omega
  by_contra hall
  push Not at hall
  apply hne
  rw [Submodule.eq_bot_iff]
  exact hall

private lemma stepExtension_le {U : ℕ} (W : Submodule (ZMod 2) (Fin U → ZMod 2))
    (w : {q : (Fin U → ZMod 2) ⧸ W // q ≠ 0}) :
    W ≤ (Submodule.span (ZMod 2) ({w.val} : Set ((Fin U → ZMod 2) ⧸ W))).comap W.mkQ := by
  intro x hx
  change W.mkQ x ∈ Submodule.span (ZMod 2) ({w.val} : Set _)
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hx]
  exact Submodule.zero_mem _

private lemma stepExtension_finrank {U : ℕ} (W : Submodule (ZMod 2) (Fin U → ZMod 2))
    (w : {q : (Fin U → ZMod 2) ⧸ W // q ≠ 0}) :
    Module.finrank (ZMod 2)
      ((Submodule.span (ZMod 2) ({w.val} : Set ((Fin U → ZMod 2) ⧸ W))).comap W.mkQ) =
      Module.finrank (ZMod 2) W + 1 := by
  let L := Submodule.span (ZMod 2) ({w.val} : Set ((Fin U → ZMod 2) ⧸ W))
  let W' := L.comap W.mkQ
  have hWle : W ≤ W' := stepExtension_le W w
  have hdimL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton w.property
  have hrk := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict W')
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (W.mkQ.domRestrict W')) =
      Module.finrank (ZMod 2) W := by
    let e : W ≃ₗ[ZMod 2] LinearMap.ker (W.mkQ.domRestrict W') :=
      { toFun := fun x ↦ ⟨⟨x.val, hWle x.property⟩, by
          simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr x.property]⟩
        invFun := fun y ↦ ⟨y.val.val, (Submodule.Quotient.mk_eq_zero W).mp y.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq.symm
  have hrange : LinearMap.range (W.mkQ.domRestrict W') = L := by
    ext q
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact hx
    · intro hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W q
      exact ⟨⟨x, hq⟩, rfl⟩
  rw [hrange, hdimL, hker] at hrk
  change Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1
  omega

/-- One-step subspace extensions of `W ≤ 𝔽₂^U` (increasing `dim` by `1`) biject with nonzero
elements of the quotient `𝔽₂^U ⧸ W`, because every 1-dimensional `𝔽₂`-subspace has a unique
nonzero element. -/
noncomputable def stepExtensionEquiv {U : ℕ} (W : Submodule (ZMod 2) (Fin U → ZMod 2)) :
    {W' : Submodule (ZMod 2) (Fin U → ZMod 2) //
        W ≤ W' ∧ Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1} ≃
      {w : (Fin U → ZMod 2) ⧸ W // w ≠ 0} := by
  classical
  refine
    { toFun := fun W' ↦
        ⟨Classical.choose (exists_nonzero_mem_map_mkQ W'.property.1 W'.property.2),
          (Classical.choose_spec (exists_nonzero_mem_map_mkQ W'.property.1 W'.property.2)).2⟩
      invFun := fun w ↦
        ⟨(Submodule.span (ZMod 2) ({w.val} : Set ((Fin U → ZMod 2) ⧸ W))).comap W.mkQ,
          stepExtension_le W w, stepExtension_finrank W w⟩
      left_inv := fun W' ↦ by
        apply Subtype.ext
        have hspec := Classical.choose_spec (exists_nonzero_mem_map_mkQ W'.property.1 W'.property.2)
        set w := Classical.choose (exists_nonzero_mem_map_mkQ W'.property.1 W'.property.2)
        have hspan_eq : Submodule.span (ZMod 2) ({w} : Set _) = W'.val.map W.mkQ := by
          have hle : Submodule.span (ZMod 2) ({w} : Set _) ≤ W'.val.map W.mkQ := by
            rw [Submodule.span_singleton_le_iff_mem]
            exact hspec.1
          refine Submodule.eq_of_le_of_finrank_eq hle ?_
          rw [finrank_span_singleton hspec.2, finrank_map_mkQ_eq_one W'.property.1 W'.property.2]
        change (Submodule.span (ZMod 2) ({w} : Set _)).comap W.mkQ = W'.val
        rw [hspan_eq]
        ext x
        simp only [Submodule.mem_comap, Submodule.mem_map]
        constructor
        · rintro ⟨y, hy, hxy⟩
          have hdiff : x - y ∈ W := by
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
            exact hxy.symm
          have hsum : (x - y) + y = x := by abel
          rw [← hsum]
          exact W'.val.add_mem (W'.property.1 hdiff) hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      right_inv := fun w ↦ by
        apply Subtype.ext
        dsimp only
        set L := Submodule.span (ZMod 2) ({w.val} : Set ((Fin U → ZMod 2) ⧸ W))
        set W' := L.comap W.mkQ
        have hmap : W'.map W.mkQ = L :=
          Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective W) L
        have hspec := Classical.choose_spec
          (exists_nonzero_mem_map_mkQ (stepExtension_le W w) (stepExtension_finrank W w))
        have hmem : Classical.choose
            (exists_nonzero_mem_map_mkQ (stepExtension_le W w) (stepExtension_finrank W w)) ∈ L :=
          hmap ▸ hspec.1
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hc01 : c = 0 ∨ c = 1 := by
          fin_cases c
          · left; rfl
          · right; rfl
        rcases hc01 with rfl | rfl
        · rw [zero_smul] at hc
          exact absurd hc.symm hspec.2
        · rw [one_smul] at hc
          exact hc.symm }

/-- Explicit membership description of `(stepExtensionEquiv W).symm w`: a vector `x` lies in the
extended subspace if and only if its coset `W.mkQ x` is either `0` or `w`. -/
theorem mem_stepExtensionEquiv_symm {U : ℕ} (W : Submodule (ZMod 2) (Fin U → ZMod 2))
    (w : {q : (Fin U → ZMod 2) ⧸ W // q ≠ 0}) (x : Fin U → ZMod 2) :
    x ∈ ((stepExtensionEquiv W).symm w).val ↔ W.mkQ x = 0 ∨ W.mkQ x = w.val := by
  change W.mkQ x ∈ Submodule.span (ZMod 2) ({w.val} : Set _) ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hc01 : c = 0 ∨ c = 1 := by
      fin_cases c
      · left; rfl
      · right; rfl
    rcases hc01 with rfl | rfl
    · left; rw [zero_smul] at hc; exact hc.symm
    · right; rw [one_smul] at hc; exact hc.symm
  · rintro (h0 | hw)
    · exact ⟨0, by rw [zero_smul, h0]⟩
    · exact ⟨1, by rw [one_smul, hw]⟩

/-- The number of partial flags `SubspaceFlag U k` ending at a fixed `k`-dimensional subspace `W`
equals `Nat.card (SubspaceFlag k k)` and is independent of `W`. -/
theorem natCard_flags_with_last {U k : ℕ} (W : Submodule (ZMod 2) (Fin U → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = k) :
    Nat.card {V : SubspaceFlag U k // V.subspace (Fin.last k) = W} =
      Nat.card (SubspaceFlag k k) := by
  let b := Module.finBasis (ZMod 2) W
  let eW : (Fin k → ZMod 2) ≃ₗ[ZMod 2] W :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hW)).trans b.equivFun.symm
  let inc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin U → ZMod 2) := W.subtype.comp eW.toLinearMap
  have hinc_inj : Function.Injective inc := (Submodule.subtype_injective W).comp eW.injective
  have hinc_range : LinearMap.range inc = W := by
    rw [LinearMap.range_comp, eW.range, Submodule.map_top, Submodule.range_subtype]
  let equivFlag : SubspaceFlag k k ≃ {V : SubspaceFlag U k // V.subspace (Fin.last k) = W} :=
    { toFun := fun F ↦
        ⟨⟨fun i ↦ (F.subspace i).map inc,
          fun i ↦ Submodule.map_mono (F.mono i),
          fun i ↦ by
            rw [← (Submodule.equivMapOfInjective inc hinc_inj (F.subspace i)).finrank_eq,
              F.finrank_eq i]⟩,
          by
            have htop : F.subspace (Fin.last k) = ⊤ :=
              Submodule.eq_top_of_finrank_eq
                (by rw [F.finrank_eq, Fin.val_last, Module.finrank_fin_fun])
            simp [htop, hinc_range]⟩
      invFun := fun V ↦
        ⟨fun i ↦ (V.val.subspace i).comap inc,
          fun i ↦ Submodule.comap_mono (V.val.mono i),
          fun i ↦ by
            have hle : V.val.subspace i ≤ LinearMap.range inc := by
              rw [hinc_range]
              exact (V.val.subspace_mono (Fin.le_last i)).trans (le_of_eq V.property)
            have hmap : ((V.val.subspace i).comap inc).map inc = V.val.subspace i :=
              Submodule.map_comap_eq_self hle
            rw [(Submodule.equivMapOfInjective inc hinc_inj
              ((V.val.subspace i).comap inc)).finrank_eq, hmap, V.val.finrank_eq i]⟩
      left_inv := fun F ↦ by
        ext i x
        simp [Submodule.mem_comap, Submodule.mem_map, hinc_inj.eq_iff]
      right_inv := fun V ↦ by
        apply Subtype.ext
        ext i x
        have hle : V.val.subspace i ≤ LinearMap.range inc := by
          rw [hinc_range]
          exact (V.val.subspace_mono (Fin.le_last i)).trans (le_of_eq V.property)
        have hmap : ((V.val.subspace i).comap inc).map inc = V.val.subspace i :=
          Submodule.map_comap_eq_self hle
        exact SetLike.ext_iff.mp hmap x }
  exact (Nat.card_congr equivFlag).symm

/-- The number of surjective linear maps `H : 𝔽₂^U → 𝔽₂^ℓ` with kernel equal to a fixed
`(U - ℓ)`-dimensional subspace `W` equals `Nat.card ((Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2))`
and is independent of `W`. -/
theorem natCard_surjective_with_ker {U ℓ : ℕ} (hℓU : ℓ ≤ U)
    (W : Submodule (ZMod 2) (Fin U → ZMod 2)) (hW : Module.finrank (ZMod 2) W = U - ℓ) :
    Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
        Function.Surjective H ∧ LinearMap.ker H = W} =
      Nat.card ((Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := by
  have hqdim : Module.finrank (ZMod 2) ((Fin U → ZMod 2) ⧸ W) = ℓ := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, hW] at hsum
    omega
  let bq := Module.finBasis (ZMod 2) ((Fin U → ZMod 2) ⧸ W)
  let eq : ((Fin U → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2) :=
    bq.equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hqdim.symm))
  let e1 : {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
      Function.Surjective H ∧ LinearMap.ker H = W} ≃
      (((Fin U → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    { toFun := fun H ↦
        (Submodule.quotEquivOfEq W (LinearMap.ker H.val) H.property.2.symm).trans
          ((LinearMap.quotKerEquivRange H.val).trans
            (LinearEquiv.ofTop (LinearMap.range H.val) (LinearMap.range_eq_top.mpr H.property.1)))
      invFun := fun φ ↦
        ⟨φ.toLinearMap.comp W.mkQ,
          φ.surjective.comp (Submodule.mkQ_surjective W),
          by
            ext x
            simp⟩
      left_inv := fun H ↦ by
        apply Subtype.ext
        ext x
        rfl
      right_inv := fun φ ↦ by
        ext q
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W q
        rfl }
  let e2 : (((Fin U → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) ≃
      ((Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    { toFun := fun φ ↦ eq.symm.trans φ
      invFun := fun ψ ↦ eq.trans ψ
      left_inv := fun φ ↦ by ext q; simp
      right_inv := fun ψ ↦ by ext y; simp }
  exact Nat.card_congr (e1.trans e2)

/-- The kernel `ker H` of a uniformly random surjective linear map `H : 𝔽₂^U → 𝔽₂^ℓ` has the exact
same distribution as the final subspace `V_k` (`k = U - ℓ`) of a uniformly random partial flag
`SubspaceFlag U k`. -/
theorem uniformSurjectiveLinearMap_map_ker_eq_uniformFlag_map_last {U ℓ : ℕ} (hℓU : ℓ ≤ U) :
    (uniformSurjectiveLinearMap U ℓ hℓU).map LinearMap.ker =
      (uniformFlag U (U - ℓ) (Nat.sub_le U ℓ)).map
        (fun V ↦ V.subspace (Fin.last (U - ℓ))) := by
  classical
  set k := U - ℓ
  have hkU : k ≤ U := Nat.sub_le U ℓ
  have _ : Finite ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    Finite.of_equiv (Matrix (Fin ℓ) (Fin U) (ZMod 2)) Matrix.toLin'.toEquiv
  have _ : Nonempty {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
      Function.Surjective H} := ⟨⟨coordProj hℓU, coordProj_surjective hℓU⟩⟩
  have _ : Finite {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
      Function.Surjective H} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have _ : Nonempty (SubspaceFlag U k) := nonempty_subspaceFlag hkU
  have _ : Finite {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have _ : ∀ W : {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k},
      Finite {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
        Function.Surjective H ∧ LinearMap.ker H = W.val} :=
    fun _ ↦ Finite.of_injective Subtype.val Subtype.val_injective
  have _ : ∀ W : {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k},
      Finite {V : SubspaceFlag U k // V.subspace (Fin.last k) = W.val} :=
    fun _ ↦ Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k} :=
    Fintype.ofFinite _
  let _ : Fintype ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := Fintype.ofFinite _
  let _ : Fintype (SubspaceFlag U k) := Fintype.ofFinite _
  have hcard_surj_pos :
      (Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
        Function.Surjective H} : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcard_sub_eq :
      Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) // Function.Surjective H} =
        Nat.card {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k} *
          Nat.card ((Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := by
    let e : {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) // Function.Surjective H} ≃
        Σ W : {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k},
          {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
            Function.Surjective H ∧ LinearMap.ker H = W.val} :=
      { toFun := fun H ↦
          have hker : Module.finrank (ZMod 2) (LinearMap.ker H.val) = k := by
            have hrk := LinearMap.finrank_range_add_finrank_ker H.val
            rw [LinearMap.range_eq_top.mpr H.property, finrank_top, Module.finrank_fin_fun,
              Module.finrank_fin_fun] at hrk
            omega
          ⟨⟨LinearMap.ker H.val, hker⟩, ⟨H.val, H.property, rfl⟩⟩
        invFun := fun ⟨_, H⟩ ↦ ⟨H.val, H.property.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨W, hW⟩, ⟨H, hH1, hH2⟩⟩ ↦ by
          dsimp only at hH2 ⊢
          subst hH2
          rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    have hfib : ∀ W : {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k},
        Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
          Function.Surjective H ∧ LinearMap.ker H = W.val} =
        Nat.card ((Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
      fun W ↦ natCard_surjective_with_ker hℓU W.val W.property
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hcard_flag_eq :
      Nat.card (SubspaceFlag U k) =
        Nat.card {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k} *
          Nat.card (SubspaceFlag k k) := by
    let e : SubspaceFlag U k ≃
        Σ W : {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k},
          {V : SubspaceFlag U k // V.subspace (Fin.last k) = W.val} :=
      { toFun := fun V ↦ ⟨⟨V.subspace (Fin.last k), by simpa using V.finrank_eq (Fin.last k)⟩,
          ⟨V, rfl⟩⟩
        invFun := fun ⟨_, V⟩ ↦ V.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨W, hW⟩, ⟨V, hV⟩⟩ ↦ by
          dsimp only at hV ⊢
          subst hV
          rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    have hfib : ∀ W : {W : Submodule (ZMod 2) (Fin U → ZMod 2) // Module.finrank (ZMod 2) W = k},
        Nat.card {V : SubspaceFlag U k // V.subspace (Fin.last k) = W.val} =
        Nat.card (SubspaceFlag k k) :=
      fun W ↦ natCard_flags_with_last W.val W.property
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hsurj_apply : ∀ H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
      uniformSurjectiveLinearMap U ℓ hℓU H =
        if Function.Surjective H then
          (Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
            Function.Surjective H} : ℝ≥0∞)⁻¹
        else 0 := by
    intro H
    rw [uniformSurjectiveLinearMap_eq_filter, PMF.filter_apply]
    let Sset : Set ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := {H | Function.Surjective H}
    have hdenom :
        ∑' a' : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
          Sset.indicator (uniformLinearMap U ℓ) a' =
          (Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
            Function.Surjective H} : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (ℓ * U))⁻¹ := by
      rw [tsum_fintype]
      have hterm : ∀ a' : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
          Sset.indicator (uniformLinearMap U ℓ) a' =
            if Function.Surjective a' then ((2 : ℝ≥0∞) ^ (ℓ * U))⁻¹ else 0 := by
        intro a'
        by_cases ha' : Function.Surjective a' <;>
          simp [Sset, Set.indicator, ha', uniformLinearMap_apply]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change Sset.indicator (uniformLinearMap U ℓ) H *
        (∑' a', Sset.indicator (uniformLinearMap U ℓ) a')⁻¹ = _
    rw [hdenom]
    by_cases hH : Function.Surjective H
    · simp only [Sset, Set.indicator, Set.mem_ofPred_eq, hH, ↓reduceIte, uniformLinearMap_apply]
      have h2ne0 : ((2 : ℝ≥0∞) ^ (ℓ * U))⁻¹ ≠ 0 := by
        simp [ENNReal.inv_eq_zero, ENNReal.pow_eq_top_iff]
      have h2netop : ((2 : ℝ≥0∞) ^ (ℓ * U))⁻¹ ≠ ⊤ := by
        simp [ENNReal.inv_eq_top]
      rw [ENNReal.mul_inv (Or.inl hcard_surj_pos) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm ((Nat.card _ : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel h2ne0 h2netop,
        one_mul]
    · simp [Sset, Set.indicator, hH]
  ext W
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  change (∑ H, if W = LinearMap.ker H then uniformSurjectiveLinearMap U ℓ hℓU H else 0) =
    ∑ V : SubspaceFlag U k, if W = V.subspace (Fin.last k) then uniformFlag U k hkU V else 0
  by_cases hW : Module.finrank (ZMod 2) W = k
  · have hlhs :
        (∑ H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
          if W = LinearMap.ker H then uniformSurjectiveLinearMap U ℓ hℓU H else 0) =
          (Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
              Function.Surjective H ∧ LinearMap.ker H = W} : ℝ≥0∞) *
            (Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
              Function.Surjective H} : ℝ≥0∞)⁻¹ := by
      have hterm : ∀ H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
          (if W = LinearMap.ker H then uniformSurjectiveLinearMap U ℓ hℓU H else 0) =
            if Function.Surjective H ∧ LinearMap.ker H = W then
              (Nat.card {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) //
                Function.Surjective H} : ℝ≥0∞)⁻¹
            else 0 := by
        intro H
        rw [hsurj_apply]
        by_cases h1 : Function.Surjective H <;> by_cases h2 : LinearMap.ker H = W
        · simp [h1, h2]
        · have h2' : W ≠ LinearMap.ker H := fun h ↦ h2 h.symm
          simp [h1, h2, h2']
        · simp [h1, h2]
        · have h2' : W ≠ LinearMap.ker H := fun h ↦ h2 h.symm
          simp [h1, h2, h2']
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hrhs :
        (∑ V : SubspaceFlag U k,
          if W = V.subspace (Fin.last k) then uniformFlag U k hkU V else 0) =
          (Nat.card {V : SubspaceFlag U k // V.subspace (Fin.last k) = W} : ℝ≥0∞) *
            (Nat.card (SubspaceFlag U k) : ℝ≥0∞)⁻¹ := by
      have hterm : ∀ V : SubspaceFlag U k,
          (if W = V.subspace (Fin.last k) then uniformFlag U k hkU V else 0) =
            if V.subspace (Fin.last k) = W then (Nat.card (SubspaceFlag U k) : ℝ≥0∞)⁻¹ else 0 := by
        intro V
        rw [uniformFlag_apply]
        by_cases hV : V.subspace (Fin.last k) = W
        · simp [hV]
        · have hV' : W ≠ V.subspace (Fin.last k) := fun h ↦ hV h.symm
          simp [hV, hV']
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hlhs, hrhs, natCard_surjective_with_ker hℓU W hW, natCard_flags_with_last W hW,
      hcard_sub_eq, hcard_flag_eq, Nat.cast_mul, Nat.cast_mul]
    have hGL_ne0 : (Nat.card ((Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) : ℝ≥0∞) ≠ 0 := by
      have _ : Nonempty ((Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := ⟨LinearEquiv.refl _ _⟩
      have _ : Finite ((Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
        Finite.of_injective (fun φ ↦ Matrix.toLin'.symm φ.toLinearMap)
          (fun a b h ↦ LinearEquiv.ext fun x ↦ by
            have := congrArg (fun M ↦ Matrix.toLin' M x) h
            simpa using this)
      exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hFk_ne0 : (Nat.card (SubspaceFlag k k) : ℝ≥0∞) ≠ 0 := by
      have _ : Nonempty (SubspaceFlag k k) := nonempty_subspaceFlag le_rfl
      exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hGL_ne0),
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hFk_ne0),
      mul_comm ((Nat.card {W : Submodule (ZMod 2) (Fin U → ZMod 2) // _} : ℝ≥0∞)⁻¹),
      ← mul_assoc, ENNReal.mul_inv_cancel hGL_ne0 (ENNReal.natCast_ne_top _), one_mul,
      mul_comm ((Nat.card {W : Submodule (ZMod 2) (Fin U → ZMod 2) // _} : ℝ≥0∞)⁻¹),
      ← mul_assoc, ENNReal.mul_inv_cancel hFk_ne0 (ENNReal.natCast_ne_top _), one_mul]
  · have hlhs :
        (∑ H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
          if W = LinearMap.ker H then uniformSurjectiveLinearMap U ℓ hℓU H else 0) = 0 := by
      refine Finset.sum_eq_zero fun H _ ↦ ?_
      rw [hsurj_apply]
      split_ifs with h1 h2
      · exfalso
        apply hW
        rw [h1]
        have hrk := LinearMap.finrank_range_add_finrank_ker H
        rw [LinearMap.range_eq_top.mpr h2, finrank_top, Module.finrank_fin_fun,
          Module.finrank_fin_fun] at hrk
        omega
      · rfl
      · rfl
    have hrhs :
        (∑ V : SubspaceFlag U k,
          if W = V.subspace (Fin.last k) then uniformFlag U k hkU V else 0) = 0 := by
      refine Finset.sum_eq_zero fun V _ ↦ ?_
      split_ifs with h1
      · exfalso
        apply hW
        rw [h1]
        simpa using V.finrank_eq (Fin.last k)
      · rfl
    rw [hlhs, hrhs]

/-- Given a prefix `V 0 ≤ ⋯ ≤ V i` and a one-step extension `W'` of `V i` of dimension `i + 1`,
the number of completions of `(V 0, ..., V i, W')` to a full flag `SubspaceFlag U k` equals
`Nat.card (SubspaceFlag (U - (i + 1)) (k - (i + 1)))` and is independent of `W'`. -/
theorem natCard_flag_suffix {U k : ℕ} (i : Fin k)
    (p : Fin (i.val + 1) → Submodule (ZMod 2) (Fin U → ZMod 2))
    (hp_mono : ∀ j : Fin i.val, p j.castSucc ≤ p j.succ)
    (hp_dim : ∀ j : Fin (i.val + 1), Module.finrank (ZMod 2) (p j) = j.val)
    (W' : Submodule (ZMod 2) (Fin U → ZMod 2))
    (hW'_le : p (Fin.last i.val) ≤ W')
    (hW'_dim : Module.finrank (ZMod 2) W' = i.val + 1) :
    Nat.card {V : SubspaceFlag U k //
        (∀ j : Fin (i.val + 1), V.subspace ⟨j.val, by omega⟩ = p j) ∧
        V.subspace i.succ = W'} =
      Nat.card (SubspaceFlag (U - (i.val + 1)) (k - (i.val + 1))) := by
  have hqdim : Module.finrank (ZMod 2) ((Fin U → ZMod 2) ⧸ W') = U - (i.val + 1) := by
    have hsum := Submodule.finrank_quotient_add_finrank W'
    rw [Module.finrank_fin_fun, hW'_dim] at hsum
    omega
  let bq := Module.finBasis (ZMod 2) ((Fin U → ZMod 2) ⧸ W')
  let eq : ((Fin U → ZMod 2) ⧸ W') ≃ₗ[ZMod 2] (Fin (U - (i.val + 1)) → ZMod 2) :=
    bq.equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hqdim.symm))
  let π : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin (U - (i.val + 1)) → ZMod 2) :=
    eq.toLinearMap.comp W'.mkQ
  have hπ_surj : Function.Surjective π := eq.surjective.comp (Submodule.mkQ_surjective W')
  have hπ_ker : LinearMap.ker π = W' := by
    ext x
    simp [π]
  have hfinrank_comap : ∀ Q : Submodule (ZMod 2) (Fin (U - (i.val + 1)) → ZMod 2),
      Module.finrank (ZMod 2) (Q.comap π) = Module.finrank (ZMod 2) Q + (i.val + 1) := by
    intro Q
    have hrk := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (Q.comap π))
    have hrange : LinearMap.range (π.domRestrict (Q.comap π)) = Q := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := hπ_surj y
        exact ⟨⟨x, hy⟩, rfl⟩
    have hker :
        Module.finrank (ZMod 2) (LinearMap.ker (π.domRestrict (Q.comap π))) = i.val + 1 := by
      let eK : W' ≃ₗ[ZMod 2] LinearMap.ker (π.domRestrict (Q.comap π)) :=
        { toFun := fun x ↦ ⟨⟨x.val, by
            change π x.val ∈ Q
            have hx0 : π x.val = 0 := (LinearMap.mem_ker.mp (hπ_ker.symm ▸ x.property))
            rw [hx0]; exact Q.zero_mem⟩, by
            change π x.val = 0
            exact LinearMap.mem_ker.mp (hπ_ker.symm ▸ x.property)⟩
          invFun := fun y ↦ ⟨y.val.val, hπ_ker ▸ y.property⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← eK.finrank_eq, hW'_dim]
    rw [hrange, hker] at hrk
    exact hrk.symm
  let equiv : SubspaceFlag (U - (i.val + 1)) (k - (i.val + 1)) ≃
      {V : SubspaceFlag U k //
        (∀ j : Fin (i.val + 1), V.subspace ⟨j.val, by omega⟩ = p j) ∧
        V.subspace i.succ = W'} :=
    { toFun := fun F ↦
        let sub : Fin (k + 1) → Submodule (ZMod 2) (Fin U → ZMod 2) := fun m ↦
          if hm : m.val < i.val + 1 then p ⟨m.val, hm⟩
          else (F.subspace ⟨m.val - (i.val + 1), by omega⟩).comap π
        have hmono : ∀ m : Fin k, sub m.castSucc ≤ sub m.succ := by
          intro m
          dsimp only [sub]
          split_ifs with h1' h2' h2'
          · have h1 : m.val < i.val := by
              simp only [Fin.val_succ] at h2'
              omega
            simpa [Fin.val_castSucc, Fin.val_succ] using hp_mono ⟨m.val, h1⟩
          · have h2 : m.val = i.val := by
              simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
              omega
            have hsub0 : m.succ.val - (i.val + 1) = 0 := by simp [Fin.val_succ]; omega
            have hF0 : F.subspace ⟨m.succ.val - (i.val + 1), by omega⟩ = ⊥ := by
              have heq : (⟨m.succ.val - (i.val + 1), by omega⟩ :
                  Fin (k - (i.val + 1) + 1)) = 0 := Fin.ext hsub0
              rw [heq, F.subspace_zero]
            rw [hF0]
            have hcomap_bot : (⊥ : Submodule (ZMod 2) _).comap π = W' := by
              ext x; simp [← hπ_ker]
            rw [hcomap_bot]
            have hlast : (⟨m.castSucc.val, h1'⟩ : Fin (i.val + 1)) = Fin.last i.val := by
              apply Fin.ext; simp [Fin.val_castSucc, h2]
            rw [hlast]
            exact hW'_le
          · exfalso
            simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
            omega
          · refine Submodule.comap_mono (F.subspace_mono ?_)
            simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
            omega
        have hdim : ∀ m : Fin (k + 1), Module.finrank (ZMod 2) (sub m) = m.val := by
          intro m
          by_cases hm : m.val < i.val + 1
          · have heq : sub m = p ⟨m.val, hm⟩ := by
              dsimp only [sub]
              split_ifs
              rfl
            exact (LinearEquiv.ofEq _ _ heq).finrank_eq.trans (hp_dim ⟨m.val, hm⟩)
          · have heq : sub m = (F.subspace ⟨m.val - (i.val + 1), by omega⟩).comap π := by
              dsimp only [sub]
              split_ifs
              rfl
            rw [(LinearEquiv.ofEq _ _ heq).finrank_eq, hfinrank_comap, F.finrank_eq]
            dsimp only
            omega
        ⟨⟨sub, hmono, hdim⟩,
          ⟨fun j ↦ by
            dsimp only [sub]
            split_ifs with hj
            · rfl
            · exact absurd j.isLt hj,
           by
            dsimp only [sub]
            split_ifs with hns
            · exfalso
              simp only [Fin.val_succ] at hns
              omega
            · have hsub0 : i.succ.val - (i.val + 1) = 0 := by simp [Fin.val_succ]
              have hF0 : F.subspace ⟨i.succ.val - (i.val + 1), by omega⟩ = ⊥ := by
                have heq : (⟨i.succ.val - (i.val + 1), by omega⟩ :
                    Fin (k - (i.val + 1) + 1)) = 0 := Fin.ext hsub0
                rw [heq, F.subspace_zero]
              rw [hF0]
              ext x; simp [← hπ_ker]⟩⟩
      invFun := fun V ↦
        ⟨fun r ↦ (V.val.subspace ⟨r.val + (i.val + 1), by omega⟩).map π,
          fun r ↦ Submodule.map_mono (V.val.subspace_mono (by
            simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]; omega)),
          fun r ↦ by
            have hW_le : W' ≤ V.val.subspace ⟨r.val + (i.val + 1), by omega⟩ :=
              (le_of_eq V.property.2.symm).trans (V.val.subspace_mono
                (i := i.succ) (j := ⟨r.val + (i.val + 1), by omega⟩)
                (by simp [Fin.le_iff_val_le_val, Fin.val_succ]))
            have hcomap_map :
                ((V.val.subspace ⟨r.val + (i.val + 1), by omega⟩).map π).comap π =
                  V.val.subspace ⟨r.val + (i.val + 1), by omega⟩ := by
              ext x
              simp only [Submodule.mem_comap, Submodule.mem_map]
              constructor
              · rintro ⟨y, hy, hxy⟩
                have hdiff : x - y ∈ W' := by
                  rw [← hπ_ker, LinearMap.mem_ker, map_sub, sub_eq_zero]
                  exact hxy.symm
                have hsum : (x - y) + y = x := by abel
                rw [← hsum]
                exact (V.val.subspace _).add_mem (hW_le hdiff) hy
              · intro hx
                exact ⟨x, hx, rfl⟩
            have hfr := hfinrank_comap ((V.val.subspace ⟨r.val + (i.val + 1), by omega⟩).map π)
            rw [hcomap_map, V.val.finrank_eq] at hfr
            exact Nat.add_right_cancel hfr.symm⟩
      left_inv := fun F ↦ by
        ext r y
        dsimp only
        split_ifs with hns
        · exfalso; omega
        · have hidx : (⟨r.val + (i.val + 1) - (i.val + 1), by omega⟩ :
              Fin (k - (i.val + 1) + 1)) = r := Fin.ext (by simp)
          rw [hidx, Submodule.map_comap_eq_of_surjective hπ_surj]
      right_inv := fun V ↦ by
        apply Subtype.ext
        ext m x
        dsimp only
        split_ifs with hm
        · have h := V.property.1 ⟨m.val, hm⟩
          have hm_eq : (⟨m.val, by omega⟩ : Fin (k + 1)) = m := Fin.ext rfl
          rw [hm_eq] at h
          rw [h]
        · have hidx : (⟨m.val - (i.val + 1) + (i.val + 1), by omega⟩ : Fin (k + 1)) = m :=
            Fin.ext (by simp; omega)
          rw [hidx]
          have hW_le : W' ≤ V.val.subspace m :=
            (le_of_eq V.property.2.symm).trans (V.val.subspace_mono (i := i.succ) (j := m)
              (by simp [Fin.le_iff_val_le_val, Fin.val_succ]; omega))
          simp only [Submodule.mem_comap, Submodule.mem_map]
          constructor
          · rintro ⟨y, hy, hxy⟩
            have hdiff : x - y ∈ W' := by
              rw [← hπ_ker, LinearMap.mem_ker, map_sub, sub_eq_zero]
              exact hxy.symm
            have hsum : (x - y) + y = x := by abel
            rw [← hsum]
            exact (V.val.subspace m).add_mem (hW_le hdiff) hy
          · intro hx
            exact ⟨x, hx, rfl⟩ }
  exact (Nat.card_congr equiv).symm

end Papers.arxiv_2605_18335
