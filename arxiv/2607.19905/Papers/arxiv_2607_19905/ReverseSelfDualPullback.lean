module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongchang Li, Zhihao Zhu, Weijun Fang, Jun
   Zhang, Sihuang Hu, "Duality and Reverse Self-Dual Constructions for Hyperderivative
   Reed-Solomon Codes", arXiv:2607.19905 (v1), https://arxiv.org/abs/2607.19905. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19905/README.md.
-/

public import Papers.arxiv_2607_19905.ReverseSelfDualGeneral

/-!
# Pullback Multiplicative Coset Constructions in General Multiplicity

This module formalizes the pullback union of multiplicative subgroup cosets
`pullbackSet H K W ξ = { α ∈ F^* : α^{r_0} ∈ ξ + W }` for general multiplicity `2 ≤ s ≤ p`
(Theorem 19, including both arbitrary-enumeration `.choose`-free and existential forms) and its
explicit `3 × 4` verification over `𝔽_9` with `s = 3, k = 6, r = 4` (Example 9).

## Source correspondence

* `Duality_of_HRS_Codes.tex` (`arXiv:2607.19905v1`):
  Section IV.B, Theorem 19, and Example 9.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19905

open Polynomial
open scoped BigOperators Matrix

/-! ### Theorem 19 & Example 9: Pullback Union of Multiplicative Subgroup Cosets -/

section MultiplicativePullbackConstruction

/-- For `ξ ∉ W` and `w ∈ W`, the shifted element `ξ + w` is nonzero in `F`. -/
theorem cosetAdd_ne_zero {F : Type*} [Field F] {p : ℕ}
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K)
    (ξ : K) (hξ : ξ ∉ W) (w : W) : ((ξ + w.1 : K) : F) ≠ 0 := by
  intro h0
  apply hξ
  have hkw : ξ + w.1 = 0 := ZeroMemClass.coe_eq_zero.mp h0
  rw [eq_neg_of_add_eq_zero_left hkw]
  exact W.neg_mem w.2

/-- The shifted element `ξ + w` viewed as a unit in `Kˣ` when `ξ ∉ W`. -/
def cosetUnit {F : Type*} [Field F] {p : ℕ}
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K)
    (ξ : K) (hξ : ξ ∉ W) (w : W) : Kˣ :=
  Units.mk0 (ξ + w.1) fun h0 ↦
    cosetAdd_ne_zero K W ξ hξ w (congrArg (K : Subfield F).subtype h0)

/-- Underlying value of `cosetUnit K W ξ hξ w` in `K`. -/
@[simp]
theorem val_cosetUnit {F : Type*} [Field F] {p : ℕ}
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K)
    (ξ : K) (hξ : ξ ∉ W) (w : W) :
    (cosetUnit K W ξ hξ w : K) = ξ + w.1 := (rfl)

/-- Canonical pullback set `A = { x ∈ F^* : x^{|H|} ∈ ξ + W }`. -/
def pullbackSet {F : Type*} [Field F] {p : ℕ} (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) (ξ : K) : Set Fˣ :=
  { x : Fˣ | ∃ w : W, ((x : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F) }

/-- Membership characterization for `pullbackSet`. -/
@[simp, grind =]
theorem mem_pullbackSet {F : Type*} [Field F] {p : ℕ} (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) (ξ : K) (x : Fˣ) :
    x ∈ pullbackSet H K W ξ ↔ ∃ w : W, ((x : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F) :=
  Iff.rfl

/-- Enumeration of the pullback union `⋃ w ∈ W, α_w H` of multiplicative subgroup cosets. -/
noncomputable def pullbackCosetEvalPoints {F : Type*} [Field F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W]
    (αCoset : W → Fˣ) : Fin (Fintype.card W * Fintype.card H) → Fˣ := fun j ↦
  let eW := Fintype.equivFin W
  let eH := Fintype.equivFin H
  let wh := finProdFinEquiv.symm j
  αCoset (eW.symm wh.1) * (eH.symm wh.2 : Fˣ)

/-- Evaluation formula for `pullbackCosetEvalPoints`. -/
@[simp]
theorem pullbackCosetEvalPoints_apply {F : Type*} [Field F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W]
    (αCoset : W → Fˣ) (j : Fin (Fintype.card W * Fintype.card H)) :
    pullbackCosetEvalPoints H K W αCoset j =
      αCoset ((Fintype.equivFin W).symm (finProdFinEquiv.symm j).1) *
        ((Fintype.equivFin H).symm (finProdFinEquiv.symm j).2 : Fˣ) := (rfl)

private lemma mem_subgroup_of_pow_card_eq_one {F : Type*} [Field F]
    (H : Subgroup Fˣ) [Fintype H] {ζ : Fˣ}
    (hζ : ((ζ : Fˣ) : F) ^ Fintype.card H = 1) : ζ ∈ H := by
  classical
  let r₀ := Fintype.card H
  let P : F[X] := Polynomial.X ^ r₀ - Polynomial.C 1
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero Fintype.card_pos 1
  let S : Finset F := Finset.univ.image fun h : H ↦ ((h : Fˣ) : F)
  have hS_card : S.card = r₀ := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Units.ext h)), Finset.card_univ]
  have hS_sub : S ⊆ P.roots.toFinset := fun a ha ↦ by
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, pow_card_eq_one,
      Subgroup.coe_one, Units.val_one, sub_self]
  have hcard_le : P.roots.toFinset.card ≤ S.card := calc
    P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = r₀ := Polynomial.natDegree_X_pow_sub_C (R := F) (n := r₀) 1
    _ = S.card := hS_card.symm
  have hζ_mem : (ζ : F) ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hS_sub hcard_le, Multiset.mem_toFinset,
      Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hζ, sub_self]
  obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hζ_mem
  simp [Units.ext hh.symm]

private lemma injective_val_pullbackCosetEvalPoints {F : Type*} [Field F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W]
    (ξ : K) (αCoset : W → Fˣ)
    (hαCoset : ∀ w : W, ((αCoset w : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F)) :
    Function.Injective fun j ↦ (pullbackCosetEvalPoints H K W αCoset j : F) := by
  let eW := Fintype.equivFin W
  let eH := Fintype.equivFin H
  intro j₁ j₂ heq
  apply finProdFinEquiv.symm.injective
  let wh₁ := finProdFinEquiv.symm j₁; let wh₂ := finProdFinEquiv.symm j₂
  have heq' : (αCoset (eW.symm wh₁.1) : F) * ((eH.symm wh₁.2 : Fˣ) : F) =
      (αCoset (eW.symm wh₂.1) : F) * ((eH.symm wh₂.2 : Fˣ) : F) := by
    simpa [pullbackCosetEvalPoints_apply, eW, eH, wh₁, wh₂] using heq
  have hpow_eq : ((ξ + (eW.symm wh₁.1).1 : K) : F) = ((ξ + (eW.symm wh₂.1).1 : K) : F) := by
    have hp1 := congrArg (· ^ Fintype.card H) heq'
    rw [mul_pow, mul_pow, hαCoset, hαCoset, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, ← Subgroup.coe_pow,
      pow_card_eq_one, pow_card_eq_one] at hp1
    simpa using hp1
  have hw_eq : wh₁.1 = wh₂.1 :=
    eW.symm.injective (Subtype.ext (add_left_cancel (RingHom.injective K.subtype hpow_eq)))
  rw [hw_eq] at heq'
  exact Prod.ext hw_eq (eH.symm.injective (Subtype.ext (Units.ext
    (mul_left_cancel₀ (αCoset (eW.symm wh₂.1)).ne_zero heq'))))

private lemma injective_pullbackCosetEvalPoints {F : Type*} [Field F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W]
    (ξ : K) (αCoset : W → Fˣ)
    (hαCoset : ∀ w : W, ((αCoset w : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F)) :
    Function.Injective (pullbackCosetEvalPoints H K W αCoset) :=
  fun _ _ h ↦ injective_val_pullbackCosetEvalPoints H K W ξ αCoset hαCoset (congrArg Units.val h)

/-- Over any field `F`, the coset-union enumeration `pullbackCosetEvalPoints` has range equal to
the canonical pullback set `pullbackSet H K W ξ`. -/
theorem range_pullbackCosetEvalPoints_eq {F : Type*} [Field F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W] (ξ : K)
    (αCoset : W → Fˣ)
    (hαCoset : ∀ w : W, ((αCoset w : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F)) :
    Set.range (pullbackCosetEvalPoints H K W αCoset) = pullbackSet H K W ξ := by
  ext x; simp only [Set.mem_range, mem_pullbackSet]; constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(Fintype.equivFin W).symm (finProdFinEquiv.symm j).1, ?_⟩
    rw [pullbackCosetEvalPoints_apply, Units.val_mul, mul_pow, hαCoset,
      ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, pow_card_eq_one,
      Subgroup.coe_one, Units.val_one, mul_one]
  · rintro ⟨w, hx⟩
    let ζ : Fˣ := (αCoset w)⁻¹ * x
    have hζ_pow : ((ζ : Fˣ) : F) ^ Fintype.card H = 1 := by
      dsimp only [ζ]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow, hαCoset w, hx,
        inv_mul_cancel₀ (by rw [← hαCoset w]; exact pow_ne_zero _ (αCoset w).ne_zero)]
    refine ⟨finProdFinEquiv (Fintype.equivFin W w,
      Fintype.equivFin H ⟨ζ, mem_subgroup_of_pow_card_eq_one H hζ_pow⟩), ?_⟩
    rw [pullbackCosetEvalPoints_apply, finProdFinEquiv.symm_apply_apply]
    dsimp only; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [ζ]

/-- **Finite-field `r_0`-th power surjectivity (`K^* ⊆ (F^*)^{r_0}`)**:
in a finite field `F` with subfield `K` and multiplicative subgroup `H ≤ F^*` of order `r_0`,
if `( |K| - 1 ) ∣ ( |F| - 1 ) / r_0`, then every `d ∈ K^*` is an `r_0`-th power in `F^*`. -/
theorem exists_pow_card_eq_of_sub_one_dvd {F : Type*} [Field F] [Fintype F]
    (K : Subfield F) [Fintype K] (H : Subgroup Fˣ) [Fintype H]
    (hdvd : (Fintype.card K - 1) ∣ (Fintype.card F - 1) / Fintype.card H)
    (d : Kˣ) :
    ∃ α : Fˣ, ((α : Fˣ) : F) ^ Fintype.card H = (d : F) := by
  classical
  have hr₀_dvd : Fintype.card H ∣ Fintype.card F - 1 := by
    have hsub := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units] at hsub
  have hprod_dvd : (Fintype.card K - 1) * Fintype.card H ∣ Fintype.card F - 1 := by
    obtain ⟨q, hq⟩ := hdvd; refine ⟨q, ?_⟩
    calc Fintype.card F - 1 = Fintype.card H * ((Fintype.card F - 1) / Fintype.card H) :=
          (Nat.mul_div_cancel' hr₀_dvd).symm
      _ = (Fintype.card K - 1) * Fintype.card H * q := by rw [hq]; ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  let d_F : Fˣ := Units.map K.subtype.toMonoidHom d
  have hdK : d ^ (Fintype.card K - 1) = 1 := by rw [← Fintype.card_units]; exact pow_card_eq_one
  have hdF : d_F ^ (Fintype.card K - 1) = 1 := by dsimp only [d_F]; rw [← map_pow, hdK, map_one]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = d_F := mem_powers_iff_mem_zpowers.mpr (hg d_F)
  have hord_dvd : Fintype.card F - 1 ∣ m * (Fintype.card K - 1) :=
    hord ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hm, hdF])
  have hdiv1 : (Fintype.card K - 1) * Fintype.card H ∣ (Fintype.card K - 1) * m := by
    rw [mul_comm (Fintype.card K - 1) m]; exact dvd_trans hprod_dvd hord_dvd
  obtain ⟨k, rfl⟩ := (Nat.mul_dvd_mul_iff_left (Nat.sub_pos_of_lt Fintype.one_lt_card)).mp hdiv1
  exact ⟨g ^ k, congrArg Units.val (by rw [← pow_mul, mul_comm k (Fintype.card H), hm] :
    (g ^ k) ^ Fintype.card H = d_F)⟩

/-- Canonical enumeration of `pullbackSet` under the finite-field divisibility hypothesis. -/
noncomputable def pullbackDvdEvalPoints {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Fintype K] [Module (ZMod p) K]
    (hdvd : (Fintype.card K - 1) ∣ (Fintype.card F - 1) / Fintype.card H)
    (W : Submodule (ZMod p) K) [Fintype W] (ξ : K) (hξ : ξ ∉ W) :
    Fin (Fintype.card W * Fintype.card H) → Fˣ :=
  pullbackCosetEvalPoints H K W fun w ↦
    (exists_pow_card_eq_of_sub_one_dvd K H hdvd (cosetUnit K W ξ hξ w)).choose

/-- Evaluation formula for `pullbackDvdEvalPoints`. -/
@[simp]
theorem pullbackDvdEvalPoints_apply {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Fintype K] [Module (ZMod p) K]
    (hdvd : (Fintype.card K - 1) ∣ (Fintype.card F - 1) / Fintype.card H)
    (W : Submodule (ZMod p) K) [Fintype W] (ξ : K) (hξ : ξ ∉ W)
    (j : Fin (Fintype.card W * Fintype.card H)) :
    pullbackDvdEvalPoints H K hdvd W ξ hξ j =
      pullbackCosetEvalPoints H K W (fun w ↦
        (exists_pow_card_eq_of_sub_one_dvd K H hdvd (cosetUnit K W ξ hξ w)).choose) j := (rfl)

/-- Under the finite-field divisibility hypothesis, `pullbackDvdEvalPoints` has range
`pullbackSet H K W ξ`. -/
theorem range_pullbackDvdEvalPoints_eq {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Fintype K] [Module (ZMod p) K]
    (hdvd : (Fintype.card K - 1) ∣ (Fintype.card F - 1) / Fintype.card H)
    (W : Submodule (ZMod p) K) [Fintype W] (ξ : K) (hξ : ξ ∉ W) :
    Set.range (pullbackDvdEvalPoints H K hdvd W ξ hξ) = pullbackSet H K W ξ :=
  range_pullbackCosetEvalPoints_eq H K W ξ
    (fun w ↦ (exists_pow_card_eq_of_sub_one_dvd K H hdvd (cosetUnit K W ξ hξ w)).choose)
    (fun w ↦ (exists_pow_card_eq_of_sub_one_dvd K H hdvd (cosetUnit K W ξ hξ w)).choose_spec)

private noncomputable def equivRangeOfInjectiveEq {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {S : Set β} (hS : Set.range f = S) : α ≃ S :=
  (Equiv.ofInjective f hf).trans
    { toFun := fun x ↦ ⟨x.1, hS ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hS.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cardinality of `pullbackSet H K W ξ` when every element of `ξ + W` is an `|H|`-th power in
`F^*`. -/
theorem natCard_pullbackSet_eq {F : Type*} [Field F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W] (ξ : K)
    (hpow : ∃ αCoset : W → Fˣ,
      ∀ w : W, ((αCoset w : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F)) :
    Nat.card (pullbackSet H K W ξ) = Fintype.card W * Fintype.card H := by
  obtain ⟨αCoset, hαCoset⟩ := hpow
  let e := equivRangeOfInjectiveEq (injective_pullbackCosetEvalPoints H K W ξ αCoset hαCoset)
    (range_pullbackCosetEvalPoints_eq H K W ξ αCoset hαCoset)
  rw [Nat.card_congr e.symm, Nat.card_fin]

/-- Cardinality of `pullbackSet H K W ξ` under the finite-field divisibility hypothesis. -/
theorem natCard_pullbackSet_eq_of_dvd {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (H : Subgroup Fˣ) [Fintype H]
    (K : Subfield F) [Fintype K] [Module (ZMod p) K]
    (hdvd : (Fintype.card K - 1) ∣ (Fintype.card F - 1) / Fintype.card H)
    (W : Submodule (ZMod p) K) [Fintype W] (ξ : K) (hξ : ξ ∉ W) :
    Nat.card (pullbackSet H K W ξ) = Fintype.card W * Fintype.card H :=
  natCard_pullbackSet_eq H K W ξ
    ⟨fun w ↦ (exists_pow_card_eq_of_sub_one_dvd K H hdvd (cosetUnit K W ξ hξ w)).choose,
     fun w ↦ (exists_pow_card_eq_of_sub_one_dvd K H hdvd (cosetUnit K W ξ hξ w)).choose_spec⟩

private lemma isReverseSelfDual_hrsCode_colEquiv {F : Type*} [Field F] {s r₁ r₂ : ℕ}
    (α : Fin r₁ → F) (V : Matrix (Fin s) (Fin r₁) Fˣ) (k : ℕ) (σ : Fin r₂ ≃ Fin r₁) :
    IsReverseSelfDual (hrsCode (α ∘ σ) (Matrix.of fun i j ↦ V i (σ j)) k) ↔
      IsReverseSelfDual (hrsCode α V k) := by
  let e : Matrix (Fin s) (Fin r₁) F ≃ₗ[F] Matrix (Fin s) (Fin r₂) F :=
    { toFun := fun M ↦ Matrix.of fun i j ↦ M i (σ j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun M ↦ Matrix.of fun i j ↦ M i (σ.symm j)
      left_inv := fun M ↦ by ext i j; simp
      right_inv := fun M ↦ by ext i j; simp }
  have he_hrs : hrsCode (α ∘ σ) (Matrix.of fun i j ↦ V i (σ j)) k =
      (hrsCode α V k).map e.toLinearMap := by
    ext M; rw [mem_hrsCode, Submodule.mem_map]; constructor
    · rintro ⟨f, hf, hM⟩
      refine ⟨hrsEvalLinearMap α V k ⟨f, hf⟩,
        by rw [hrsCode_def]; exact LinearMap.mem_range_self _ _, ?_⟩
      ext i j; change hrsEvalLinearMap α V k ⟨f, hf⟩ i (σ j) = M i j
      rw [hrsEvalLinearMap_apply]; exact hM i j
    · rintro ⟨N, hN, rfl⟩; obtain ⟨f, hf, hN⟩ :=
      mem_hrsCode.mp hN; exact ⟨f, hf, fun i j ↦ hN i (σ j)⟩
  have he_rev : ∀ A B : Matrix (Fin s) (Fin r₁) F,
      reverseBilinearForm (e A) (e B) = reverseBilinearForm A B := fun A B ↦ by
    simp only [reverseBilinearForm_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ A i j * B (Fin.rev i) j)
  have he_dual : matrixReverseDual ((hrsCode α V k).map e.toLinearMap) =
      (matrixReverseDual (hrsCode α V k)).map e.toLinearMap := by
    ext B; simp only [mem_matrixReverseDual, Submodule.mem_map, LinearEquiv.coe_coe]; constructor
    · intro hB; refine ⟨e.symm B, fun A hA ↦ ?_, e.apply_symm_apply B⟩
      rw [← he_rev A (e.symm B), e.apply_symm_apply]; exact hB (e A) ⟨A, hA, rfl⟩
    · rintro ⟨D, hD, rfl⟩ _ ⟨A, hA, rfl⟩; rw [he_rev]; exact hD A hA
  rw [he_hrs, isReverseSelfDual_def, isReverseSelfDual_def, he_dual]
  exact (Submodule.map_injective_of_injective e.injective).eq_iff

private theorem isReverseSelfDual_hrsCode_multPullback_of_cosetRep {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (H : Subgroup Fˣ) [Fintype H] (hr₀_mod : Fintype.card H % p = 1)
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W]
    (ξ : K) (hξ : ξ ∉ W)
    (αCoset : W → Fˣ)
    (hαCoset : ∀ w : W, ((αCoset w : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F))
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s ≤ p)
    (heven : Even (s * (Fintype.card W * Fintype.card H)))
    (η : Fˣ)
    (V : Matrix (Fin s) (Fin (Fintype.card W * Fintype.card H)) Fˣ)
    (hV : ∀ (i : Fin s) (j : Fin (Fintype.card W * Fintype.card H)),
      let α₀ : Fˣ := pullbackCosetEvalPoints H K W αCoset j
      (V i j : F) * (V (Fin.rev i) j : F) =
        (η : F) * (α₀ : F) ^ s * ((α₀ : F) ^ (Fintype.card H * s))⁻¹) :
    let r := Fintype.card W * Fintype.card H
    let α : Fin r → F := fun j ↦ (pullbackCosetEvalPoints H K W αCoset j : F)
    IsReverseSelfDual (hrsCode α V (s * r / 2)) := by
  intro r α
  let eW := Fintype.equivFin W
  let eH := Fintype.equivFin H
  let r₀ := Fintype.card H
  have hr₀_pos : 1 ≤ r₀ := Fintype.card_pos
  have hs_pos : 1 ≤ s := by omega
  let dVal : W → F := fun w ↦ ((ξ + w.1 : K) : F)
  have hdVal_ne : ∀ w : W, dVal w ≠ 0 := cosetAdd_ne_zero K W ξ hξ
  have hα : Function.Injective α := injective_val_pullbackCosetEvalPoints H K W ξ αCoset hαCoset
  rw [isReverseSelfDual_hrsCode_iff hs_pos heven hα V
    (fun j ↦ (η : F) * α j ^ s * (α j ^ (r₀ * s))⁻¹) (fun i j ↦ hV i j)]
  have hH_sum : ∀ n : ℕ, (∑ ζ : H, ((ζ : Fˣ) : F) ^ n) = if r₀ ∣ n then (r₀ : F) else 0 := by
    intro n
    by_cases hdvd : r₀ ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      have h1 : ∀ ζ : H, ((ζ : Fˣ) : F) ^ (r₀ * q) = 1 := fun ζ ↦ by
        rw [pow_mul, ← Units.val_pow_eq_pow_val, show r₀ = Fintype.card H from rfl,
          ← Subgroup.coe_pow, pow_card_eq_one, Subgroup.coe_one, Units.val_one, one_pow]
      simp [dvd_mul_right, h1, r₀]
    · simp only [hdvd, ↓reduceIte]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
      have hord : orderOf g = r₀ := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
      have hg_pow_ne : (g : Fˣ) ^ n ≠ 1 :=
        fun h1 ↦ hdvd (hord ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext h1))
      have hmul_eq : ((g : Fˣ) : F) ^ n * (∑ ζ : H, ((ζ : Fˣ) : F) ^ n) =
          ∑ ζ : H, ((ζ : Fˣ) : F) ^ n := by
        rw [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun ζ _ ↦ ?_).trans
          (Equiv.sum_comp (Equiv.mulLeft g) (fun ζ : H ↦ ((ζ : Fˣ) : F) ^ n))
        simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, Units.val_mul, mul_pow]
      have hsub0 : (((g : Fˣ) : F) ^ n - 1) * (∑ ζ : H, ((ζ : Fˣ) : F) ^ n) = 0 := by
        linear_combination hmul_eq
      exact (mul_eq_zero.mp hsub0).resolve_left fun h0 ↦ hg_pow_ne (Units.ext (sub_eq_zero.mp h0))
  have hmod_hr₀ : ∀ h : ℕ, 1 ≤ h → (h * r₀ - 1) % p = (h - 1) % p := fun h hh ↦ by
    have hsplit : h * r₀ - 1 = (h - 1) * r₀ + (r₀ - 1) := by
      calc h * r₀ - 1 = ((h - 1) + 1) * r₀ - 1 := by congr 2; omega
        _ = (h - 1) * r₀ + (r₀ - 1) := by rw [add_mul, one_mul]; omega
    have hr1_mod : (r₀ - 1) % p = 0 := by
      have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
      rw [show r₀ = Fintype.card H from rfl]
      exact Nat.sub_mod_eq_zero_of_mod_eq (hr₀_mod.trans (Nat.mod_eq_of_lt hp_gt1).symm)
    rw [hsplit, Nat.add_mod, Nat.mul_mod, hr₀_mod, mul_one, hr1_mod, add_zero, Nat.mod_mod,
      Nat.mod_mod]
  intro m hm
  by_cases hdvd : r₀ ∣ m + s
  · obtain ⟨h, hh⟩ := hdvd
    have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero fun hh0 ↦ by simp [hh0] at hh; omega
    by_cases hhs : h < s
    · have hmod1 : (h * r₀ - 1) % p = h - 1 := by
        rw [hmod_hr₀ h hh_pos]; exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (s - 1) % p = s - 1 := Nat.mod_eq_of_lt (by omega : s - 1 < p)
      rw [hh, mul_comm r₀ h, lucas_natCast_choose_step F p (h * r₀ - 1) (s - 1), hmod1, hmod2,
        Nat.choose_eq_zero_of_lt (by omega : h - 1 < s - 1), Nat.cast_zero, zero_mul, zero_mul]
    · push Not at hhs
      let j := h - s
      have hj_lt : j < Fintype.card W * s - s := by
        have hm' : r₀ * h < s * (Fintype.card W * r₀) := by dsimp only [r₀] at hh ⊢; omega
        have : h < Fintype.card W * s := by nlinarith
        omega
      have hchoose_eq :
          (Nat.choose (m + s - 1) (s - 1) : F) = (Nat.choose (j + s - 1) (s - 1) : F) := by
        have hjs : j + s - 1 = h - 1 := by omega
        rw [hh, mul_comm r₀ h, hjs, lucas_natCast_choose_step F p (h * r₀ - 1) (s - 1),
          lucas_natCast_choose_step F p (h - 1) (s - 1), hmod_hr₀ h hh_pos,
          Nat.div_eq_of_lt (by omega : s - 1 < p)]
        simp [Nat.choose_zero_right]
      have hsum_eq : (∑ idx : Fin r, ((η : F) * α idx ^ s * (α idx ^ (r₀ * s))⁻¹) * α idx ^ m) =
          (η : F) * (r₀ : F) * ∑ w : W, dVal w ^ j := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.mul_sum]
        refine (Fintype.sum_equiv eW _ _ fun _ ↦ rfl).symm.trans (Finset.sum_congr rfl fun w _ ↦
          (Fintype.sum_equiv eH _ _ fun _ ↦ rfl).symm.trans ?_)
        have hterm : ∀ ζ : H, ((η : F) * α (finProdFinEquiv (eW w, eH ζ)) ^ s *
            (α (finProdFinEquiv (eW w, eH ζ)) ^ (r₀ * s))⁻¹) * α (finProdFinEquiv (eW w,
              eH ζ)) ^ m =
            ((η : F) * dVal w ^ j) * ((ζ : Fˣ) : F) ^ (m + s) := fun ζ ↦ by
          have hα_val : α (finProdFinEquiv (eW w, eH ζ)) = (αCoset w : F) * ((ζ : Fˣ) : F) := by
            dsimp only [α]; rw [pullbackCosetEvalPoints_apply, finProdFinEquiv.symm_apply_apply]
            dsimp only; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Units.val_mul]
          have hpow_split : (αCoset w : F) ^ (m + s) = dVal w ^ s * dVal w ^ j := by
            rw [hh, pow_mul, hαCoset w, ← pow_add, show s + j = h by omega]
          rw [hα_val, mul_pow, mul_pow, mul_pow, pow_mul ((ζ : Fˣ) : F) r₀ s,
            show r₀ = Fintype.card H from rfl, ← Units.val_pow_eq_pow_val (ζ : Fˣ) r₀,
            ← Subgroup.coe_pow, pow_card_eq_one, Subgroup.coe_one, Units.val_one, one_pow, mul_one,
            pow_mul (αCoset w : F) r₀ s, hαCoset w]
          calc
            (η : F) * ((αCoset w : F) ^ s * ((ζ : Fˣ) : F) ^ s) * (dVal w ^ s)⁻¹ *
                ((αCoset w : F) ^ m * ((ζ : Fˣ) : F) ^ m)
              = (η : F) * ((αCoset w : F) ^ (m + s) * (dVal w ^ s)⁻¹) *
                  ((ζ : Fˣ) : F) ^ (m + s) := by rw [pow_add, pow_add]; ring
            _ = (η : F) * (dVal w ^ j * (dVal w ^ s * (dVal w ^ s)⁻¹)) *
                  ((ζ : Fˣ) : F) ^ (m + s) := by rw [hpow_split]; ring
            _ = (η : F) * dVal w ^ j * ((ζ : Fˣ) : F) ^ (m + s) := by
                  rw [mul_inv_cancel₀ (pow_ne_zero s (hdVal_ne w)), mul_one]
        simp_rw [hterm, ← Finset.mul_sum, hH_sum (m + s)]
        split_ifs with hd <;> [ring; exact absurd ⟨h, hh⟩ hd]
      have hlem_coe : (Nat.choose (j + s - 1) (s - 1) : F) * ∑ w : W, dVal w ^ j = 0 := by
        let WF : Submodule (ZMod p) F :=
          { carrier := Set.range fun w : W ↦ (w.1 : F)
            add_mem' := by rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, K.coe_add _ _⟩
            zero_mem' := ⟨0, K.coe_zero⟩
            smul_mem' := by
              rintro c _ ⟨w, rfl⟩
              exact ⟨c • w, by rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul,
                Nat.cast_smul_eq_nsmul]; exact K.coe_nsmul _ _⟩ }
        let hbij_W : W ≃ WF :=
          { toFun := fun w ↦ ⟨(w.1 : F), ⟨w, rfl⟩⟩
            invFun := fun x ↦ x.2.choose
            left_inv := fun w ↦ Subtype.ext (K.subtype.injective
              (⟨w, rfl⟩ : ∃ w' : W, (w'.1 : F) = (w.1 : F)).choose_spec)
            right_inv := fun x ↦ Subtype.ext x.2.choose_spec }
        let : Fintype WF := Fintype.ofEquiv W hbij_W
        have hcard_WF : Fintype.card WF = Fintype.card W := Fintype.card_congr hbij_W.symm
        have hlemF :
            (Nat.choose (j + s - 1) (s - 1) : F) * ∑ x : WF, ((ξ : F) + (x : F)) ^ j = 0 := by
          by_cases hsp_eq : s = p
          · have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
            simpa [pow_one, mul_one, hsp_eq] using
              affineSubspace_choose_mul_sum_pow_eq_zero (F := F) WF (ξ : F) 1 (t := 1)
                le_rfl (by omega) (by rw [hcard_WF]; simpa [pow_one, mul_one, hsp_eq] using hj_lt)
          · simpa [pow_zero, one_mul] using
              affineSubspace_choose_mul_sum_pow_eq_zero (F := F) WF (ξ : F) 0 (t := s)
                hs_pos (by omega) (by rw [hcard_WF]; simpa [pow_zero, one_mul] using hj_lt)
        rw [← Equiv.sum_comp hbij_W] at hlemF
        exact hlemF
      rw [hchoose_eq, hsum_eq]
      linear_combination ((η : F) * (r₀ : F)) * hlem_coe
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hinner0 : ∀ w : Fin (Fintype.card W),
        (∑ y : Fin (Fintype.card H), ((η : F) * α (finProdFinEquiv (w, y)) ^ s *
            (α (finProdFinEquiv (w, y)) ^ (r₀ * s))⁻¹) * α (finProdFinEquiv (w, y)) ^ m) = 0 :=
      fun w ↦ by
        refine (Fintype.sum_equiv eH _ _ fun _ ↦ rfl).symm.trans ?_
        have hterm : ∀ ζ : H, ((η : F) * α (finProdFinEquiv (w, eH ζ)) ^ s *
              (α (finProdFinEquiv (w, eH ζ)) ^ (r₀ * s))⁻¹) * α (finProdFinEquiv (w, eH ζ)) ^ m =
            ((η : F) * ((αCoset (eW.symm w) : F) ^ (m + s) * (dVal (eW.symm w) ^ s)⁻¹)) *
              ((ζ : Fˣ) : F) ^ (m + s) := fun ζ ↦ by
          have hα_val : α (finProdFinEquiv (w, eH ζ)) =
              (αCoset (eW.symm w) : F) * ((ζ : Fˣ) : F) := by
            dsimp only [α]; rw [pullbackCosetEvalPoints_apply, finProdFinEquiv.symm_apply_apply]
            dsimp only; rw [Equiv.symm_apply_apply, Units.val_mul]
          rw [hα_val, mul_pow, mul_pow, mul_pow, pow_mul ((ζ : Fˣ) : F) r₀ s,
            ← Units.val_pow_eq_pow_val (ζ : Fˣ) r₀, show r₀ = Fintype.card H from rfl,
            ← Subgroup.coe_pow, pow_card_eq_one, Subgroup.coe_one, Units.val_one, one_pow, mul_one,
            pow_mul (αCoset (eW.symm w) : F) (Fintype.card H) s, hαCoset (eW.symm w), pow_add]
          ring
        simp_rw [hterm, ← Finset.mul_sum, hH_sum (m + s)]
        split_ifs
        exact mul_zero _
    simp [hinner0]

/-- **Theorem 19 (Pullback union of multiplicative cosets for general multiplicity)**:
let `F` have prime characteristic `p`, `2 ≤ s ≤ p`, `H ≤ F^*` be a finite multiplicative
subgroup of order `r_0` with `r_0 ≡ 1 (mod p)`, `K ≤ F` be a finite subfield, `W ≤ K` be an
`𝔽_p`-linear subspace, `ξ ∈ K \ W`, and `D = ξ + W ⊆ K^*`. Assume every `d ∈ D` is an `r_0`-th
power in `F^*`, and let `A = { α ∈ F^* : α^{r_0} ∈ D }`. If `s |A|` is even and
`V ∈ (F^*)^{s × |A|}` satisfies `v_{i, α} v_{s - 1 - i, α} = η α^s (α^{r_0 s})⁻¹` (`η ∈ F^*`),
then `HRS_{s |A| / 2}(A, V, s, |A|)` is reverse self-dual. -/
theorem isReverseSelfDual_hrsCode_multPullback {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (H : Subgroup Fˣ) [Fintype H] (hr₀_mod : Fintype.card H % p = 1)
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W]
    (ξ : K) (hξ : ξ ∉ W)
    (hpow_surj : ∀ w : W, ∃ α : Fˣ, ((α : Fˣ) ^ Fintype.card H : Fˣ) =
      Units.mk0 ((ξ + w.1 : K) : F) (cosetAdd_ne_zero K W ξ hξ w))
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s ≤ p)
    (heven : Even (s * (Fintype.card W * Fintype.card H)))
    (η : Fˣ)
    (V : Matrix (Fin s) (Fin (Fintype.card W * Fintype.card H)) Fˣ)
    (hV : ∀ (i : Fin s) (j : Fin (Fintype.card W * Fintype.card H)),
      let α₀ : Fˣ := pullbackCosetEvalPoints H K W (fun w ↦ (hpow_surj w).choose) j
      (V i j : F) * (V (Fin.rev i) j : F) =
        (η : F) * (α₀ : F) ^ s * ((α₀ : F) ^ (Fintype.card H * s))⁻¹) :
    let r := Fintype.card W * Fintype.card H
    let α : Fin r → F := fun j ↦
      (pullbackCosetEvalPoints H K W (fun w ↦ (hpow_surj w).choose) j : F)
    IsReverseSelfDual (hrsCode α V (s * r / 2)) :=
  isReverseSelfDual_hrsCode_multPullback_of_cosetRep H hr₀_mod K W ξ hξ
    (fun w ↦ (hpow_surj w).choose)
    (fun w ↦ congrArg Units.val (hpow_surj w).choose_spec)
    hs2 hsp heven η V hV

/-- **Theorem 19 (Arbitrary-enumeration form over `pullbackSet`)**:
for any bijection `eA : Fin (|W| * |H|) ≃ pullbackSet H K W ξ` and multiplier matrix
`V ∈ (F^*)^{s × |A|}` satisfying `v_{i, α} v_{s - 1 - i, α} = η α^s (α^{r_0 s})⁻¹`, the pullback
code `HRS_{s |A| / 2}(A, V, s, |A|)` is reverse self-dual. -/
theorem isReverseSelfDual_hrsCode_multPullback_equiv {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (H : Subgroup Fˣ) [Fintype H] (hr₀_mod : Fintype.card H % p = 1)
    (K : Subfield F) [Module (ZMod p) K] (W : Submodule (ZMod p) K) [Fintype W]
    (ξ : K)
    (eA : Fin (Fintype.card W * Fintype.card H) ≃ pullbackSet H K W ξ)
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s ≤ p)
    (heven : Even (s * (Fintype.card W * Fintype.card H)))
    (η : Fˣ)
    (V : Matrix (Fin s) (Fin (Fintype.card W * Fintype.card H)) Fˣ)
    (hV : ∀ (i : Fin s) (j : Fin (Fintype.card W * Fintype.card H)),
      (V i j : F) * (V (Fin.rev i) j : F) =
        (η : F) * ((eA j : Fˣ) : F) ^ s * (((eA j : Fˣ) : F) ^ (Fintype.card H * s))⁻¹) :
    let r := Fintype.card W * Fintype.card H
    let α : Fin r → F := fun j ↦ ((eA j : Fˣ) : F)
    IsReverseSelfDual (hrsCode α V (s * r / 2)) := by
  classical
  intro r α
  let r₀ := Fintype.card H
  let : Fintype (pullbackSet H K W ξ) := Fintype.ofEquiv _ eA
  have hcardA : Fintype.card (pullbackSet H K W ξ) = r := by
    rw [Fintype.card_congr eA.symm, Fintype.card_fin]
  let fiberW : pullbackSet H K W ξ → W := fun x ↦ x.2.choose
  let fiber (w : W) : Finset (pullbackSet H K W ξ) := Finset.univ.filter fun x ↦ fiberW x = w
  have hsum_fib : (∑ w : W, (fiber w).card) = r := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fiberW)
      (s := (Finset.univ : Finset (pullbackSet H K W ξ))) (t := (Finset.univ : Finset W))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, hcardA] at h; exact h.symm
  have hle_fib : ∀ w : W, (fiber w).card ≤ r₀ := fun w ↦ by
    by_cases hne : (fiber w).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      let φ : fiber w → H := fun x ↦ ⟨(x₀.1)⁻¹ * x.1.1, by
        apply mem_subgroup_of_pow_card_eq_one H
        have h0 := x₀.2.choose_spec; have h1 := x.1.2.choose_spec
        rw [show x₀.2.choose = w from (Finset.mem_filter.mp hx₀).2] at h0
        rw [show x.1.2.choose = w from (Finset.mem_filter.mp x.2).2] at h1
        rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow, h0, h1,
          inv_mul_cancel₀ (by rw [← h0]; exact pow_ne_zero _ x₀.1.ne_zero)]⟩
      exact (Fintype.card_le_of_injective φ fun _ _ h ↦ Subtype.ext (Subtype.ext
        (mul_left_cancel (congrArg Subtype.val h)))).trans_eq' (Fintype.card_coe _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
  have hpow_surj : ∀ w : W, ∃ u : Fˣ, ((u : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F) :=
    fun w₀ ↦ by
      by_contra hnone
      have hcard0 : (fiber w₀).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact hnone ⟨x.1, ((Finset.mem_filter.mp hx).2) ▸ x.2.choose_spec⟩
      have hsplit := (Finset.add_sum_erase Finset.univ (fun w ↦ (fiber w).card)
        (Finset.mem_univ w₀)).symm
      have hbound : (∑ w ∈ Finset.univ.erase w₀, (fiber w).card) ≤ (Fintype.card W - 1) * r₀ :=
        (Finset.sum_le_sum fun w _ ↦ hle_fib w).trans_eq (by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w₀),
            Finset.card_univ, smul_eq_mul])
      have hlt' : (Fintype.card W - 1) * r₀ < Fintype.card W * r₀ :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt Fintype.card_pos Nat.one_pos) Fintype.card_pos
      have h_eq : (∑ w ∈ Finset.univ.erase w₀, (fiber w).card) = Fintype.card W * r₀ := by
        calc (∑ w ∈ Finset.univ.erase w₀, (fiber w).card)
            = (∑ w : W, (fiber w).card) := by rw [hsplit, hcard0, zero_add]
          _ = Fintype.card W * r₀ := hsum_fib
      omega
  let αCoset : W → Fˣ := fun w ↦ (hpow_surj w).choose
  have hαCoset : ∀ w : W, ((αCoset w : Fˣ) : F) ^ Fintype.card H = ((ξ + w.1 : K) : F) :=
    fun w ↦ (hpow_surj w).choose_spec
  have hξ : ξ ∉ W := fun hmem ↦ by
    have hpow0 := hαCoset ⟨-ξ, W.neg_mem hmem⟩
    simp only [add_neg_cancel, ZeroMemClass.coe_zero] at hpow0
    exact pow_ne_zero _ (αCoset ⟨-ξ, W.neg_mem hmem⟩).ne_zero hpow0
  let αEval := pullbackCosetEvalPoints H K W αCoset
  let e₀ : Fin r ≃ pullbackSet H K W ξ := equivRangeOfInjectiveEq
    (injective_pullbackCosetEvalPoints H K W ξ αCoset hαCoset)
    (range_pullbackCosetEvalPoints_eq H K W ξ αCoset hαCoset)
  let σ : Fin r ≃ Fin r := eA.trans e₀.symm
  have hσ_val : ∀ j : Fin r, αEval (σ j) = (eA j : Fˣ) := fun j ↦ by
    change ((e₀ (σ j) : pullbackSet H K W ξ) : Fˣ) = (eA j : Fˣ); simp [σ]
  let V₀ : Matrix (Fin s) (Fin r) Fˣ := Matrix.of fun i j ↦ V i (σ.symm j)
  have hV₀ : ∀ (i : Fin s) (j : Fin r), let α₀ := pullbackCosetEvalPoints H K W αCoset j
      (V₀ i j : F) * (V₀ (Fin.rev i) j : F) =
        (η : F) * (α₀ : F) ^ s * ((α₀ : F) ^ (Fintype.card H * s))⁻¹ := fun i j ↦ by
    have hej : (eA (σ.symm j) : Fˣ) = αEval j := by simpa using (hσ_val (σ.symm j)).symm
    simpa [V₀, Matrix.of_apply, hej, αEval] using hV i (σ.symm j)
  have hperm := (isReverseSelfDual_hrsCode_colEquiv (fun j ↦ (αEval j : F)) V₀ (s * r / 2) σ).mpr
    (isReverseSelfDual_hrsCode_multPullback_of_cosetRep H hr₀_mod K W ξ hξ αCoset hαCoset
      hs2 hsp heven η V₀ hV₀)
  have hα_eq : ((fun j ↦ (αEval j : F)) ∘ σ) = α := funext fun j ↦ congrArg Units.val (hσ_val j)
  have hV_eq : (Matrix.of fun i j ↦ V₀ i (σ j)) = V := by ext i j; simp [V₀]
  rwa [hα_eq, hV_eq] at hperm

/-- **Theorem 19 (Finite-field divisibility form)**:
for a finite field `F` of prime characteristic `p`, subfield `K ≤ F`, multiplicative subgroup
`H ≤ F^*` of order `r_0 ≡ 1 (mod p)` with `( |K| - 1 ) ∣ ( |F| - 1 ) / r_0`, `𝔽_p`-subspace
`W ≤ K`, `ξ ∈ K \ W`, `2 ≤ s ≤ p` with `s |W| r_0` even, and symmetric multipliers `V`, the
pullback code `HRS_{s |A| / 2}(A, V, s, |A|)` is reverse self-dual. -/
theorem isReverseSelfDual_hrsCode_multPullback_of_dvd {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (H : Subgroup Fˣ) [Fintype H] (hr₀_mod : Fintype.card H % p = 1)
    (K : Subfield F) [Fintype K] [Module (ZMod p) K]
    (hdvd : (Fintype.card K - 1) ∣ (Fintype.card F - 1) / Fintype.card H)
    (W : Submodule (ZMod p) K) [Fintype W] (ξ : K) (hξ : ξ ∉ W)
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s ≤ p)
    (heven : Even (s * (Fintype.card W * Fintype.card H)))
    (η : Fˣ)
    (V : Matrix (Fin s) (Fin (Fintype.card W * Fintype.card H)) Fˣ)
    (hV : ∀ (i : Fin s) (j : Fin (Fintype.card W * Fintype.card H)),
      let α₀ : Fˣ := pullbackDvdEvalPoints H K hdvd W ξ hξ j
      (V i j : F) * (V (Fin.rev i) j : F) =
        (η : F) * (α₀ : F) ^ s * ((α₀ : F) ^ (Fintype.card H * s))⁻¹) :
    let r := Fintype.card W * Fintype.card H
    let α : Fin r → F := fun j ↦ (pullbackDvdEvalPoints H K hdvd W ξ hξ j : F)
    IsReverseSelfDual (hrsCode α V (s * r / 2)) :=
  isReverseSelfDual_hrsCode_multPullback_of_cosetRep H hr₀_mod K W ξ hξ
    (fun w ↦ (exists_pow_card_eq_of_sub_one_dvd K H hdvd (cosetUnit K W ξ hξ w)).choose)
    (fun w ↦ (exists_pow_card_eq_of_sub_one_dvd K H hdvd (cosetUnit K W ξ hξ w)).choose_spec)
    hs2 hsp heven η V hV

/-- **Theorem 19 (Existential form under finite-field divisibility)**:
under the hypotheses of `isReverseSelfDual_hrsCode_multPullback_of_dvd`, if `s` is even or every
`η α_j^s (α_j^{r_0 s})⁻¹` is a square in `F^*`, then there exists a multiplier matrix
`V ∈ (F^*)^{s × |A|}` making `HRS_{s |A| / 2}(A, V, s, |A|)` reverse self-dual. -/
theorem exists_isReverseSelfDual_hrsCode_multPullback {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (H : Subgroup Fˣ) [Fintype H] (hr₀_mod : Fintype.card H % p = 1)
    (K : Subfield F) [Fintype K] [Module (ZMod p) K]
    (hdvd : (Fintype.card K - 1) ∣ (Fintype.card F - 1) / Fintype.card H)
    (W : Submodule (ZMod p) K) [Fintype W] (ξ : K) (hξ : ξ ∉ W)
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s ≤ p)
    (heven : Even (s * (Fintype.card W * Fintype.card H)))
    (η : Fˣ)
    (hsq : Even s ∨ ∀ j : Fin (Fintype.card W * Fintype.card H),
      let α₀ : Fˣ := pullbackDvdEvalPoints H K hdvd W ξ hξ j
      IsSquare (η * α₀ ^ s * (α₀ ^ (Fintype.card H * s))⁻¹)) :
    let r := Fintype.card W * Fintype.card H
    let α : Fin r → F := fun j ↦ (pullbackDvdEvalPoints H K hdvd W ξ hξ j : F)
    ∃ V : Matrix (Fin s) (Fin r) Fˣ,
      (∀ (i : Fin s) (j : Fin r),
        let α₀ : Fˣ := pullbackDvdEvalPoints H K hdvd W ξ hξ j
        (V i j : F) * (V (Fin.rev i) j : F) =
          (η : F) * (α₀ : F) ^ s * ((α₀ : F) ^ (Fintype.card H * s))⁻¹) ∧
      IsReverseSelfDual (hrsCode α V (s * r / 2)) := by
  let r := Fintype.card W * Fintype.card H
  let lam : Fin r → Fˣ := fun j ↦
    let α₀ : Fˣ := pullbackDvdEvalPoints H K hdvd W ξ hξ j
    η * α₀ ^ s * (α₀ ^ (Fintype.card H * s))⁻¹
  obtain ⟨V, hV⟩ := exists_symmetricMultiplierMatrix_fun s r lam hsq
  have hV' : ∀ (i : Fin s) (j : Fin r),
      let α₀ : Fˣ := pullbackDvdEvalPoints H K hdvd W ξ hξ j
      (V i j : F) * (V (Fin.rev i) j : F) =
        (η : F) * (α₀ : F) ^ s * ((α₀ : F) ^ (Fintype.card H * s))⁻¹ := fun i j ↦ by
    simpa [lam, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] using hV i j
  exact ⟨V, hV', isReverseSelfDual_hrsCode_multPullback_of_dvd H hr₀_mod K hdvd W ξ hξ
    hs2 hsp heven η V hV'⟩

/-- Local `Fintype` instance on `GaloisField 3 2`. -/
noncomputable local instance instFintypeGF9 : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite _

/-- Local `Fintype` instance on `(⊥ : Subfield (GaloisField 3 2))`. -/
noncomputable local instance instFintypeBotSubfieldGF9 :
    Fintype (⊥ : Subfield (GaloisField 3 2)) :=
  Fintype.ofFinite _

private lemma card_gf9 : Fintype.card (GaloisField 3 2) = 9 := by
  rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card (p := 3) (n := 2) (by decide)

private lemma orderOf_primitive_gf9 {g : (GaloisField 3 2)ˣ}
    (hg : ∀ x : (GaloisField 3 2)ˣ, x ∈ Subgroup.zpowers g) : orderOf g = 8 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
    Fintype.card_units, card_gf9]

/-- **Example 9 (`𝔽_9`, `s = 3`, `k = 6`, `r = 4`)**:
over `𝔽_9 = GaloisField 3 2` with subgroup `H ≤ 𝔽_9^*` of order `r_0 = 4` (`4 % 3 = 1`),
prime subfield `K = ⊥`, `W = ⊥ ≤ K`, `ξ = 1`, `s = 3`, and `V` satisfying
`v_{i, α} v_{2 - i, α} = α^3 (α^{12})⁻¹`, `HRS_6(H, V, 3, 4)` is reverse self-dual. -/
theorem example9_multPullback_gf9 (H : Subgroup (GaloisField 3 2)ˣ) [Fintype H]
    (hH_card : Fintype.card H = 4)
    (hpow_surj : ∀ w : (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2))),
      ∃ α : (GaloisField 3 2)ˣ, (α ^ Fintype.card H : (GaloisField 3 2)ˣ) =
        Units.mk0
          (((1 : (⊥ : Subfield (GaloisField 3 2))) + w.1 :
            (⊥ : Subfield (GaloisField 3 2))) : GaloisField 3 2)
          (fun h0 ↦ by
            have hkw : (1 : (⊥ : Subfield (GaloisField 3 2))) + w.1 = 0 :=
              ZeroMemClass.coe_eq_zero.mp h0
            have hw0 : w.1 = 0 := (Submodule.mem_bot (ZMod 3)).mp w.2
            rw [hw0, add_zero] at hkw
            exact one_ne_zero hkw))
    (V : Matrix (Fin 3)
      (Fin (Fintype.card (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2))) *
        Fintype.card H))
      (GaloisField 3 2)ˣ)
    (hV : ∀ i j,
      let eW := Fintype.equivFin (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2)))
      let eH := Fintype.equivFin H
      let wh := finProdFinEquiv.symm j
      let α₀ : (GaloisField 3 2)ˣ :=
        (hpow_surj (eW.symm wh.1)).choose * (eH.symm wh.2 : (GaloisField 3 2)ˣ)
      (V i j : GaloisField 3 2) * (V (Fin.rev i) j : GaloisField 3 2) =
        (α₀ : GaloisField 3 2) ^ 3 * ((α₀ : GaloisField 3 2) ^ (Fintype.card H * 3))⁻¹) :
    let eW := Fintype.equivFin (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2)))
    let eH := Fintype.equivFin H
    let r :=
      Fintype.card (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2))) * Fintype.card H
    let α : Fin r → GaloisField 3 2 := fun j ↦
      let wh := finProdFinEquiv.symm j
      ((hpow_surj (eW.symm wh.1)).choose * (eH.symm wh.2 : (GaloisField 3 2)ˣ) : GaloisField 3 2)
    IsReverseSelfDual (hrsCode α V (3 * r / 2)) := by
  have h1_not_W :
      (1 : (⊥ : Subfield (GaloisField 3 2))) ∉
        (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2))) := by
    rw [Submodule.mem_bot]; exact one_ne_zero
  have heven :
      Even (3 * (Fintype.card (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2))) *
        Fintype.card H)) :=
    ⟨3 * 2 * Fintype.card (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2))), by
      rw [hH_card]; ring⟩
  exact isReverseSelfDual_hrsCode_multPullback (F := GaloisField 3 2) (p := 3)
    H (by omega : Fintype.card H % 3 = 1)
    (⊥ : Subfield (GaloisField 3 2))
    (⊥ : Submodule (ZMod 3) (⊥ : Subfield (GaloisField 3 2)))
    1 h1_not_W hpow_surj (by decide : 2 ≤ 3) le_rfl heven 1 V
    (fun i j ↦ by have h := hV i j; dsimp only at h ⊢; rw [Units.val_one, one_mul]; exact h)

/-- **Unconditional non-vacuous witness for Example 9 (`𝔽_9`, `s = 3`, `k = 6`, `r = 4`)**:
there explicitly exist a subgroup `H ≤ 𝔽_9^*` of order `r_0 = 4` (namely `⟨g^2⟩` for a primitive
element `g ∈ 𝔽_9^*`) and a symmetric multiplier matrix `V ∈ (𝔽_9^*)^{3 × 4}` satisfying
`v_{i, α} v_{2 - i, α} = α^3 (α^{12})⁻¹` such that `HRS_6(H, V, 3, 4)` is reverse self-dual. -/
theorem exists_example9_multPullback_gf9 :
    let F := GaloisField 3 2
    let K : Subfield F := ⊥
    let W : Submodule (ZMod 3) K := ⊥
    let ξ : K := 1
    ∃ (H : Subgroup Fˣ) (_instH : Fintype H)
      (hdvd : (Fintype.card K - 1) ∣ (Fintype.card F - 1) / Fintype.card H)
      (V : Matrix (Fin 3) (Fin (Fintype.card W * Fintype.card H)) Fˣ),
      Fintype.card H = 4 ∧
      (∀ (i : Fin 3) (j : Fin (Fintype.card W * Fintype.card H)),
        let eW := Fintype.equivFin W
        let eH := Fintype.equivFin H
        let wh := finProdFinEquiv.symm j
        let w := eW.symm wh.1
        let d_w : Kˣ := Units.mk0 (ξ + w.1) (fun h0 ↦ by
          have hw0 : w.1 = 0 := (Submodule.mem_bot (ZMod 3)).mp w.2
          rw [hw0, add_zero] at h0
          exact one_ne_zero h0)
        let α₀ : Fˣ :=
          (exists_pow_card_eq_of_sub_one_dvd K H hdvd d_w).choose * (eH.symm wh.2 : Fˣ)
        (V i j : F) * (V (Fin.rev i) j : F) =
          (α₀ : F) ^ 3 * ((α₀ : F) ^ (Fintype.card H * 3))⁻¹) ∧
      (let eW := Fintype.equivFin W
       let eH := Fintype.equivFin H
       let r := Fintype.card W * Fintype.card H
       let α : Fin r → F := fun j ↦
         let wh := finProdFinEquiv.symm j
         let w := eW.symm wh.1
         let d_w : Kˣ := Units.mk0 (ξ + w.1) (fun h0 ↦ by
           have hw0 : w.1 = 0 := (Submodule.mem_bot (ZMod 3)).mp w.2
           rw [hw0, add_zero] at h0
           exact one_ne_zero h0)
         ((exists_pow_card_eq_of_sub_one_dvd K H hdvd d_w).choose * (eH.symm wh.2 : Fˣ) : F)
       IsReverseSelfDual (hrsCode α V 6)) := by
  intro F K W ξ
  have hK_card : Fintype.card K = 3 := Nat.card_eq_fintype_card.symm.trans (Subfield.card_bot F 3)
  have hW_card : Fintype.card W = 1 := Fintype.card_unique
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = 8 := orderOf_primitive_gf9 hg
  let H : Subgroup Fˣ := Subgroup.zpowers (g ^ 2)
  let instH : Fintype H := Fintype.ofFinite H
  have hH_card : @Fintype.card H instH = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, orderOf_pow, hg_ord]; decide
  have hdvd : (Fintype.card K - 1) ∣ (@Fintype.card F _ - 1) / @Fintype.card H instH := by
    rw [hK_card, card_gf9, hH_card]
  let eW := Fintype.equivFin W
  let eH := @Fintype.equivFin H instH
  let d_of : W → Kˣ := fun w ↦ Units.mk0 (ξ + w.1) (fun h0 ↦ one_ne_zero (by
    rw [(Submodule.mem_bot (ZMod 3)).mp w.2, add_zero] at h0; exact h0))
  let α₀_of : Fin (Fintype.card W * @Fintype.card H instH) → Fˣ := fun j ↦
    let wh := finProdFinEquiv.symm j
    (exists_pow_card_eq_of_sub_one_dvd K H hdvd (d_of (eW.symm wh.1))).choose *
      (eH.symm wh.2 : Fˣ)
  have hα₀_pow4 : ∀ j, (α₀_of j) ^ 4 = 1 := fun j ↦ by
    dsimp only [α₀_of]; rw [mul_pow]
    have h1 : ((exists_pow_card_eq_of_sub_one_dvd K H hdvd
        (d_of (eW.symm (finProdFinEquiv.symm j).1))).choose) ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← hH_card, (exists_pow_card_eq_of_sub_one_dvd
        K H hdvd (d_of (eW.symm (finProdFinEquiv.symm j).1))).choose_spec,
        Subsingleton.elim (eW.symm (finProdFinEquiv.symm j).1) 0]
      simp [d_of, ξ])
    have h2 : ((eH.symm (finProdFinEquiv.symm j).2 : Fˣ)) ^ 4 = 1 := by
      rw [← hH_card, ← Subgroup.coe_pow, pow_card_eq_one, Subgroup.coe_one]
    rw [h1, h2, mul_one]
  have hsq : ∀ j, IsSquare (1 * α₀_of j ^ 3 * (α₀_of j ^ (@Fintype.card H instH * 3))⁻¹) :=
    fun j ↦ by
      obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = α₀_of j := mem_powers_iff_mem_zpowers.mpr (hg (α₀_of j))
      obtain ⟨t, ht⟩ : 8 ∣ m * 4 :=
        hg_ord ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hm, hα₀_pow4 j])
      have hk : (g ^ 2) ^ t = α₀_of j := by rw [← pow_mul, show 2 * t = m by omega, hm]
      let c := g ^ (t * 3) * (g ^ (t * (@Fintype.card H instH * 3)))⁻¹
      refine ⟨c, ?_⟩
      dsimp only [c]; rw [one_mul, ← hk, ← sq, mul_pow, inv_pow]; simp only [← pow_mul]
      rw [show 2 * t * 3 = t * 3 * 2 by ring,
        show 2 * t * (@Fintype.card H instH * 3) = t * (@Fintype.card H instH * 3) * 2 by ring]
  have h1_not_W : ξ ∉ W := by rw [Submodule.mem_bot]; exact one_ne_zero
  have heven : Even (3 * (Fintype.card W * @Fintype.card H instH)) := by
    rw [hW_card, hH_card]; exact ⟨6, rfl⟩
  obtain ⟨V, hV, hcode⟩ := @exists_isReverseSelfDual_hrsCode_multPullback F _ _ 3 _ _ _
    H instH (by omega : @Fintype.card H instH % 3 = 1)
    K _ _ hdvd W _ ξ h1_not_W 3 (by decide : 2 ≤ 3) le_rfl heven 1 (Or.inr hsq)
  have hV' : ∀ (i : Fin 3) (j : Fin (Fintype.card W * @Fintype.card H instH)),
      (V i j : F) * (V (Fin.rev i) j : F) =
        (α₀_of j : F) ^ 3 * ((α₀_of j : F) ^ (@Fintype.card H instH * 3))⁻¹ :=
    fun i j ↦ by simpa [α₀_of, d_of] using hV i j
  rw [show 3 * (Fintype.card W * @Fintype.card H instH) / 2 = 6 by rw [hW_card, hH_card]] at hcode
  exact ⟨H, instH, hdvd, V, hH_card, hV', by simpa [α₀_of, d_of] using hcode⟩

/-- **Example 9 (Explicit `3 × 4` matrix over `𝔽_9`)**:
for any primitive element `g ∈ 𝔽_9^*`, with `H = ⟨g^2⟩`, `α = ![1, g^2, 2, g^6]`, and the
explicit multiplier matrix `V = !![1, g^2, 2, g^6; 1, g^3, g^2, g; 1, 2, 1, 2]`,
`v_{i, j} v_{2 - i, j} = α_j^3 (α_j^{12})⁻¹` and `HRS_6(H, V, 3, 4)` is reverse self-dual. -/
theorem example9_multPullback_gf9_explicitMatrix (g : (GaloisField 3 2)ˣ)
    (hg : ∀ x : (GaloisField 3 2)ˣ, x ∈ Subgroup.zpowers g) :
    let F := GaloisField 3 2
    let u2 : Fˣ := Units.mk0 (2 : F) (fun h0 ↦ by
      have hcast : ((2 : ℕ) : F) = 0 := by simpa using h0
      exact absurd ((CharP.cast_eq_zero_iff F 3 2).mp hcast) (by decide))
    let V : Matrix (Fin 3) (Fin 4) Fˣ :=
      Matrix.of ![![1, g ^ 2, u2, g ^ 6], ![1, g ^ 3, g ^ 2, g], ![1, u2, 1, u2]]
    let α : Fin 4 → F := ![1, (g ^ 2 : F), 2, (g ^ 6 : F)]
    (∀ (i : Fin 3) (j : Fin 4),
      (V i j : F) * (V (Fin.rev i) j : F) = α j ^ 3 * (α j ^ 12)⁻¹) ∧
    IsReverseSelfDual (hrsCode α V 6) := by
  classical
  intro F u2 V α
  have hg_ord : orderOf g = 8 := orderOf_primitive_gf9 hg
  have hg8 : g ^ 8 = 1 := hg_ord ▸ pow_orderOf_eq_one g
  have hg_pow_mod : ∀ n : ℕ, g ^ n = g ^ (n % 8) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, hg8, one_pow, one_mul]
  have hg4_eq : g ^ 4 = u2 := by
    have h4sq : ((g ^ 4 : Fˣ) : F) ^ 2 - 1 = 0 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 4 * 2 = 8 from rfl, hg8, Units.val_one,
        sub_self]
    have hfac : (((g ^ 4 : Fˣ) : F) - 1) * (((g ^ 4 : Fˣ) : F) + 1) = 0 := by
      linear_combination h4sq
    have hne1 : ((g ^ 4 : Fˣ) : F) ≠ 1 := fun h1 ↦ by
      have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (Units.ext h1)); omega
    have hneg1 : ((g ^ 4 : Fˣ) : F) = -1 :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1))
    have h3 : ((3 : ℕ) : F) = 0 := CharP.cast_eq_zero F 3
    exact Units.ext (hneg1.trans (eq_neg_of_add_eq_zero_left (by norm_cast : (2 : F) + 1 = 0)).symm)
  let αᵤ : Fin 4 → Fˣ := ![1, g ^ 2, u2, g ^ 6]
  have hα_coe : ∀ j : Fin 4, (αᵤ j : F) = α j := fun j ↦ by
    fin_cases j <;> simp [αᵤ, α, u2, Units.val_pow_eq_pow_val]
  have hαᵤ_pow : ∀ j : Fin 4, αᵤ j = g ^ (2 * j.1) := fun j ↦ by
    fin_cases j <;> simp [αᵤ, ← hg4_eq]
  have hαᵤ_pow4 : ∀ j : Fin 4, αᵤ j ^ 4 = 1 := fun j ↦ by
    rw [hαᵤ_pow j, ← pow_mul, show 2 * j.1 * 4 = 8 * j.1 by ring, pow_mul, hg8, one_pow]
  let vExp : Matrix (Fin 3) (Fin 4) ℕ :=
    Matrix.of ![![0, 2, 4, 6], ![0, 3, 2, 1], ![0, 4, 0, 4]]
  have hV_pow : ∀ (i : Fin 3) (j : Fin 4), V i j = g ^ vExp i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [V, vExp, ← hg4_eq]
  have hV : ∀ (i : Fin 3) (j : Fin 4),
      (V i j : F) * (V (Fin.rev i) j : F) = α j ^ 3 * (α j ^ 12)⁻¹ := fun i j ↦ by
    have h12 : αᵤ j ^ 12 = 1 := by
      rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, hαᵤ_pow4 j, one_pow]
    have hunit : V i j * V (Fin.rev i) j = αᵤ j ^ 3 * (αᵤ j ^ 12)⁻¹ := by
      rw [h12, inv_one, mul_one, hV_pow, hV_pow, ← pow_add, hαᵤ_pow, ← pow_mul, hg_pow_mod,
        hg_pow_mod (2 * j.1 * 3), show (vExp i j + vExp (Fin.rev i) j) % 8 = (2 * j.1 * 3) % 8 by
          fin_cases i <;> fin_cases j <;> decide]
    simpa [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hα_coe j] using
      congrArg Units.val hunit
  refine ⟨hV, ?_⟩
  let H : Subgroup Fˣ := Subgroup.zpowers (g ^ 2)
  let instH : Fintype H := Fintype.ofFinite H
  have hH_card : @Fintype.card H instH = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, orderOf_pow, hg_ord]; decide
  let K : Subfield F := ⊥; let W : Submodule (ZMod 3) K := ⊥; let ξ : K := 1
  have hcard_prod : Fintype.card W * @Fintype.card H instH = 4 := by
    rw [Fintype.card_unique, hH_card, one_mul]
  let toA : Fin 4 → pullbackSet H K W ξ := fun j ↦ ⟨αᵤ j, ⟨0, by
    have h4 := congrArg Units.val (hαᵤ_pow4 j)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h4; simpa [ξ, hH_card] using h4⟩⟩
  have htoA_inj : Function.Injective toA := fun j₁ j₂ h ↦ by
    have hpow_eq : g ^ (2 * j₁.1) = g ^ (2 * j₂.1) := by
      rw [← hαᵤ_pow j₁, ← hαᵤ_pow j₂]; exact congrArg Subtype.val h
    have hlt : ∀ j : Fin 4, 2 * j.1 < orderOf g := fun j ↦ by rw [hg_ord]; omega
    exact Fin.ext (by have := pow_injOn_Iio_orderOf (hlt j₁) (hlt j₂) hpow_eq; omega)
  have htoA_surj : Function.Surjective toA := fun ⟨x, w, hx⟩ ↦ by
    have hx4 : x ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← hH_card]
      simpa [ξ, (Submodule.mem_bot (ZMod 3)).mp w.2] using hx)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = x := mem_powers_iff_mem_zpowers.mpr (hg x)
    obtain ⟨t, ht⟩ : 8 ∣ m * 4 := hg_ord ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hm, hx4])
    have hx_pow : (g ^ 2) ^ (t % 4) = x := by
      have ht_eq : (g ^ 2) ^ t = (g ^ 2) ^ (t % 4) := by
        conv_lhs => rw [← Nat.div_add_mod t 4, pow_add, ← pow_mul, ← mul_assoc,
          show 2 * 4 = 8 from rfl, pow_mul, hg8, one_pow, one_mul]
      rw [← ht_eq, ← pow_mul, show 2 * t = m by omega, hm]
    refine ⟨⟨t % 4, Nat.mod_lt t (by decide)⟩, Subtype.ext ?_⟩
    dsimp only [toA]; rw [hαᵤ_pow, pow_mul]; exact hx_pow
  let eA : Fin (Fintype.card W * @Fintype.card H instH) ≃ pullbackSet H K W ξ :=
    (finCongr hcard_prod).trans (Equiv.ofBijective toA ⟨htoA_inj, htoA_surj⟩)
  have heven : Even (3 * (Fintype.card W * @Fintype.card H instH)) := by
    rw [hcard_prod]; exact ⟨6, rfl⟩
  have hV_eA : ∀ (i : Fin 3) (j : Fin (Fintype.card W * @Fintype.card H instH)),
      (V i (finCongr hcard_prod j) : F) * (V (Fin.rev i) (finCongr hcard_prod j) : F) =
        (1 : Fˣ) * ((eA j : Fˣ) : F) ^ 3 *
          (((eA j : Fˣ) : F) ^ (@Fintype.card H instH * 3))⁻¹ := fun i j ↦ by
    have heA_val : ((eA j : Fˣ) : F) = α (finCongr hcard_prod j) := hα_coe (finCongr hcard_prod j)
    have h12 : α (finCongr hcard_prod j) ^ (@Fintype.card H instH * 3) =
        α (finCongr hcard_prod j) ^ 12 := by congr 1; rw [hH_card]
    rw [heA_val, Units.val_one, one_mul, h12]; exact hV i (finCongr hcard_prod j)
  have hcode := isReverseSelfDual_hrsCode_multPullback_equiv (p := 3)
    H (by omega : @Fintype.card H instH % 3 = 1) K W ξ eA (by decide : 2 ≤ 3) le_rfl heven 1
    (Matrix.of fun i j ↦ V i (finCongr hcard_prod j)) hV_eA
  have hperm := (isReverseSelfDual_hrsCode_colEquiv _ _ _ (finCongr hcard_prod).symm).mpr hcode
  have hα_eq : ((fun j ↦ ((eA j : Fˣ) : F)) ∘ (finCongr hcard_prod).symm) = α := funext fun j ↦ by
    dsimp only [Function.comp_apply, eA, Equiv.trans_apply, Equiv.apply_symm_apply]; exact hα_coe j
  have hV_eq : (Matrix.of fun i j ↦
      (Matrix.of fun i j ↦ V i (finCongr hcard_prod j)) i ((finCongr hcard_prod).symm j)) = V := by
    ext i j; simp
  have hr6 : 3 * (Fintype.card W * @Fintype.card H instH) / 2 = 6 := by rw [hcard_prod]
  rwa [hα_eq, hV_eq, hr6] at hperm

end MultiplicativePullbackConstruction

end Papers.arxiv_2607_19905
