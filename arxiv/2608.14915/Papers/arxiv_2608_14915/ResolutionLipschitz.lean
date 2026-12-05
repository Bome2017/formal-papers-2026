module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14915.GafvertTheorem

/-!
# 1-Lipschitzness of Free Resolutions and Cokernels on Presentation Cones

Sections 10.3–10.4 (`\label{sdgdfhgh}`, lines 2125–2197) of
Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`) under standard Lean axioms:

- the resolution map $\mathrm{res}_P \colon \mathcal{S}_P \to
  \mathrm{Fun}([1], \mathrm{tame}([0, \infty)^\ell, \mathrm{vec}_K))$ sending $(v, w) \in
  \mathcal{S}_P$ to $\bigoplus_{j=1}^m K(v_j, -) \xrightarrow{P} \bigoplus_{i=1}^n K(w_i, -)$;
- Proposition 10.3 (`dist_resMap_le`): $\mathrm{res}_P$ is $1$-Lipschitz with respect to $d_N$,
  proved via coordinatewise joins $(v \vee v', w \vee w') \in \mathcal{S}_P$ and simplicity of $N$;
- Corollary 10.4 (`cokerResMap`, `cokerResMapIsoCokernel`, `dist_cokerResMap_le`): composing
  $\mathrm{res}_P$ with the cokernel functor is $1$-Lipschitz with respect to $d_N$.

## Main declarations

- `Persistence.tameFreeTupleIncl`, `Persistence.toValuation_tameFreeTupleIncl`: coordinatewise
  inclusions on free tuple functors and exact evaluation of `(contourNorm K c).toValuation`.
- `Persistence.resMap`, `Persistence.resMap_obj_zero`, `Persistence.resMap_obj_one`,
  `Persistence.resMap_map_zero_one`, `Persistence.resMapIncl`: resolution object `\mathrm{res}_P`
  and naturality along coordinatewise inequalities in $\mathcal{S}_P$.
- `Persistence.dist_resMap_le`, `Persistence.dist_resMap_le_of_isSimpleNorm`: Proposition 10.3.
- `Persistence.cokerResMap`, `Persistence.cokerResMapIsoCokernel`,
  `Persistence.dist_cokerResMap_le`, `Persistence.dist_cokerResMap_le_of_isSimpleNorm`,
  `Persistence.betti_bounds_cokerResMap`, `Persistence.exists_cokerResMap_of_betti_subset`:
  Corollary 10.4 and Betti-diagram realization on presentation cones.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - `\label{sdgdfhgh}` (lines 2126–2138): `Persistence.resMap`, `Persistence.resMap_obj_zero`,
    `Persistence.resMap_obj_one`, `Persistence.resMap_map_zero_one`.
  - `\label{sgdghjfgj}` (Proposition 10.3, lines 2139–2184): `Persistence.resMapIncl`,
    `Persistence.toValuation_arrow_resMapIncl`, `Persistence.dist_resMap_le_sup_add_sup`,
    `Persistence.dist_resMap_le`, `Persistence.dist_resMap_le_of_isSimpleNorm`.
  - `\label{adgjkk}` (Corollary 10.4, lines 2186–2196): `Persistence.cokerResMap`,
    `Persistence.cokerResMapIsoCokernel`, `Persistence.dist_cokerResMap_le`,
    `Persistence.dist_cokerResMap_le_of_isSimpleNorm`.

## Formalization Notes

* In the proof of Proposition 10.3 (`\label{sgdghjfgj}`, lines 2168–2174 of `arXiv:2608.14915v1`),
  the displayed upper bounds on $N(\phi_0)$, $N(\psi_0)$, $N(\phi_1)$, and $N(\psi_1)$ transpose
  the arguments of the step function $\delta$, writing $N(\phi_0) \le \max_i \delta(v'_i, v_i)$ for
  $\phi_0 \colon \bigoplus_{i=1}^m K(v_i \vee v'_i, -) \hookrightarrow \bigoplus_{i=1}^m K(v_i, -)$
  and $N(\psi_0) \le \max_i \delta(v_i, v'_i)$ for $\psi_0$. For the standard contour in dimension
  $1$ with $m = 1$, $v_1 = 0$, and $v'_1 = 1$, one has $N(\phi_0) = \delta(0, 1) = 1 > 0 =
  \delta(1, 0)$ (see `tameFreeTupleIncl_sup_left_not_le_swapped_stepFunction`). Restoring
  $N(\phi_0) = \sup_i \delta(v_i, v'_i)$ and $N(\psi_0) = \sup_i \delta(v'_i, v_i)$
  (`toValuation_tameFreeTupleIncl_sup_left`, `toValuation_tameFreeTupleIncl_sup_right`) leaves the
  sum $N(\phi_0, \phi_1) + N(\psi_0, \psi_1)$ on lines 2177–2182 and Proposition 10.3 unchanged.
-/

@[expose] public section
open scoped NNReal ENNReal
noncomputable section

namespace Papers.arxiv_2608_14915.Persistence

open CategoryTheory CategoryTheory.Limits ZeroObject

universe u

/-- For a monomorphism `f` in an abelian category, `N.toValuation f = N (cokernel f)`. -/
theorem toValuation_eq_of_mono {M : Type*} [Category* M] [Abelian M] (N : AbelianNorm M)
    {X Y : M} (f : X ⟶ Y) [Mono f] :
    N.toValuation f = N (cokernel f) := by
  have hk : IsZero (kernel f) := KernelFork.IsLimit.isZero_of_mono (limit.isLimit _)
  rw [AbelianNorm.toValuation_apply, N.map_eq_zero_of_isZero hk, zero_add]

section FreeTupleInclusions

variable (K : Type u) [Field K] (ℓ : ℕ)

/-- Coordinatewise inclusion `⨁_{j=1}^m K(w_j, -) ↪ ⨁_{j=1}^m K(v_j, -)` in `TameFunctor K ℓ`
for `v ≤ w` in `ParamTuple ℓ m`. -/
@[simps! hom]
def tameFreeTupleIncl {m : ℕ} {v w : ParamTuple ℓ m} (hvw : v ≤ w) :
    tameFreeTuple K ℓ w ⟶ tameFreeTuple K ℓ v :=
  ObjectProperty.homMk
    (biproduct.map fun j : Fin m ↦ freeOneIncl K ℓ (WithTop.coe_le_coe.mpr (hvw j)))

@[simp]
theorem tameFreeTupleIncl_refl {m : ℕ} (v : ParamTuple ℓ m) :
    tameFreeTupleIncl K ℓ (le_refl v) = 𝟙 (tameFreeTuple K ℓ v) := by
  apply InducedCategory.hom_ext
  change biproduct.map (fun j : Fin m ↦ freeOneIncl K ℓ (le_refl ↑(v j))) =
    𝟙 (⨁ fun j : Fin m ↦ freeOne K ℓ ↑(v j))
  exact biproduct.hom_ext' _ _ fun j ↦ by simp

@[simp, reassoc]
theorem tameFreeTupleIncl_comp {m : ℕ} {u v w : ParamTuple ℓ m} (huv : u ≤ v) (hvw : v ≤ w) :
    tameFreeTupleIncl K ℓ hvw ≫ tameFreeTupleIncl K ℓ huv =
      tameFreeTupleIncl K ℓ (huv.trans hvw) := by
  apply InducedCategory.hom_ext
  change biproduct.map (fun j : Fin m ↦ freeOneIncl K ℓ (WithTop.coe_le_coe.mpr (hvw j))) ≫
      biproduct.map (fun j : Fin m ↦ freeOneIncl K ℓ (WithTop.coe_le_coe.mpr (huv j))) =
    biproduct.map (fun j : Fin m ↦ freeOneIncl K ℓ (WithTop.coe_le_coe.mpr ((huv.trans hvw) j)))
  exact biproduct.hom_ext' _ _ fun j ↦ by
    rw [biproduct.ι_map_assoc, biproduct.ι_map, biproduct.ι_map, freeOneIncl_comp_assoc]

/-- Every coordinatewise inclusion `tameFreeTupleIncl K ℓ hvw` is a monomorphism. -/
instance instMonoTameFreeTupleIncl {m : ℕ} {v w : ParamTuple ℓ m} (hvw : v ≤ w) :
    Mono (tameFreeTupleIncl K ℓ hvw) := by
  let f : freeTuple K ℓ w ⟶ freeTuple K ℓ v :=
    biproduct.map fun j : Fin m ↦ freeOneIncl K ℓ (WithTop.coe_le_coe.mpr (hvw j))
  have hf : Mono f := ⟨fun {Z} g₁ g₂ hg ↦ biproduct.hom_ext _ _ fun j ↦ by
    refine (cancel_mono (freeOneIncl K ℓ (WithTop.coe_le_coe.mpr (hvw j)))).mp ?_
    have hπ := congrArg (· ≫ biproduct.π (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) j) hg
    simpa only [f, Category.assoc, biproduct.map_π] using hπ⟩
  exact (isTame K ℓ).ι.mono_of_mono_map hf

/-- Canonical isomorphism identifying `⨁ j, tameFreeOne K ℓ ↑(v j)` with `tameFreeTuple K ℓ v`. -/
@[simps]
def tameBiproductFreeOneIso {m : ℕ} (v : ParamTuple ℓ m) :
    (⨁ fun j : Fin m ↦ tameFreeOne K ℓ ↑(v j)) ≅ tameFreeTuple K ℓ v where
  hom := biproduct.desc fun j : Fin m ↦
    ObjectProperty.homMk (biproduct.ι (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) j)
  inv := biproduct.lift fun j : Fin m ↦
    ObjectProperty.homMk (biproduct.π (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) j)
  hom_inv_id := biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun k ↦ by
    apply InducedCategory.hom_ext
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    change biproduct.ι (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) j ≫
        biproduct.π (fun j' : Fin m ↦ freeOne K ℓ ↑(v j')) k =
      (biproduct.ι (fun j' : Fin m ↦ tameFreeOne K ℓ ↑(v j')) j ≫
        biproduct.π (fun j' : Fin m ↦ tameFreeOne K ℓ ↑(v j')) k).hom
    by_cases hjk : j = k
    · subst hjk; simp; rfl
    · simp [biproduct.ι_π_ne _ hjk]; rfl
  inv_hom_id := by
    have _ := preservesBinaryBiproducts_of_preservesBinaryProducts (isTame K ℓ).ι
    have _ : (isTame K ℓ).ι.Additive :=
      Functor.additive_of_preservesBinaryBiproducts (isTame K ℓ).ι
    rw [biproduct.lift_desc]
    apply (isTame K ℓ).ι.map_injective
    rw [(isTame K ℓ).ι.map_sum]
    exact biproduct.total

variable {K ℓ}

/-- Naturality of `tameFreeTupleHomOfCone` with respect to coordinatewise parameter inclusions. -/
@[reassoc]
theorem tameFreeTupleIncl_comp_tameFreeTupleHomOfCone {m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p q : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (hq : q ∈ presentationCone ℓ P) (h₁ : p.1 ≤ q.1) (h₂ : p.2 ≤ q.2) :
    tameFreeTupleIncl K ℓ h₁ ≫ tameFreeTupleHomOfCone K ℓ hp =
      tameFreeTupleHomOfCone K ℓ hq ≫ tameFreeTupleIncl K ℓ h₂ :=
  InducedCategory.hom_ext (map_freeOneIncl_comp_freeTupleHomOfCone K ℓ hp hq h₁ h₂)

private lemma tameFreeTupleIncl_eq_biproduct_map {m : ℕ} {v w : ParamTuple ℓ m} (hvw : v ≤ w) :
    tameFreeTupleIncl K ℓ hvw =
      (tameBiproductFreeOneIso K ℓ w).inv ≫
        biproduct.map (fun j : Fin m ↦ tameFreeOneIncl K ℓ (WithTop.coe_le_coe.mpr (hvw j))) ≫
          (tameBiproductFreeOneIso K ℓ v).hom := by
  refine (Iso.eq_inv_comp (tameBiproductFreeOneIso K ℓ w)).mpr (biproduct.hom_ext' _ _ fun j ↦ ?_)
  rw [tameBiproductFreeOneIso_hom, tameBiproductFreeOneIso_hom, biproduct.ι_desc_assoc,
    biproduct.ι_map_assoc, biproduct.ι_desc]
  apply InducedCategory.hom_ext
  exact biproduct.ι_map (fun j' : Fin m ↦ freeOneIncl K ℓ (WithTop.coe_le_coe.mpr (hvw j'))) j

private def finBiproductSuccIso {C : Type*} [Category* C] [Abelian C] {m : ℕ}
    (X : Fin (m + 1) → C) :
    (⨁ X) ≅ X 0 ⊞ (⨁ fun i : Fin m ↦ X i.succ) where
  hom := biproduct.desc
    (Fin.cases biprod.inl fun i ↦ biproduct.ι (fun j : Fin m ↦ X j.succ) i ≫ biprod.inr)
  inv := biprod.desc (biproduct.ι X 0) (biproduct.desc fun i : Fin m ↦ biproduct.ι X i.succ)
  hom_inv_id := biproduct.hom_ext' _ _ fun k ↦ by induction k using Fin.cases <;> simp
  inv_hom_id := by
    apply biprod.hom_ext'
    · simp
    · exact biproduct.hom_ext' _ _ fun _ ↦ by simp

private lemma finBiproductSuccIso_map {C : Type*} [Category* C] [Abelian C] {m : ℕ}
    {X Y : Fin (m + 1) → C} (f : ∀ j : Fin (m + 1), X j ⟶ Y j) :
    biproduct.map f =
      (finBiproductSuccIso X).hom ≫
        biprod.map (f 0) (biproduct.map fun i : Fin m ↦ f i.succ) ≫
          (finBiproductSuccIso Y).inv :=
  biproduct.hom_ext' _ _ fun k ↦ by induction k using Fin.cases <;> simp [finBiproductSuccIso]

private lemma fin_univ_sup_succ {m : ℕ} (g : Fin (m + 1) → ℝ≥0∞) :
    Finset.univ.sup g = max (g 0) (Finset.univ.sup fun i : Fin m ↦ g i.succ) := by
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (max_le
    (Finset.le_sup (f := g) (Finset.mem_univ 0))
    (Finset.sup_le fun i _ ↦ Finset.le_sup (f := g) (Finset.mem_univ i.succ)))
  exact Fin.cases (le_max_left _ _)
    (fun i ↦ (Finset.le_sup (f := fun j : Fin m ↦ g j.succ) (Finset.mem_univ i)).trans
      (le_max_right _ _)) k

/-- For any finite family of morphisms `f` in `TameFunctor K ℓ`, `contourValuation K c` evaluates
`biproduct.map f` as the supremum of `contourValuation K c (f j)`. -/
theorem contourValuation_biproduct_map (c : Contour ℓ) :
    ∀ {m : ℕ} {X Y : Fin m → TameFunctor K ℓ} (f : ∀ j : Fin m, X j ⟶ Y j),
      contourValuation K c (biproduct.map f) =
        Finset.univ.sup fun j : Fin m ↦ contourValuation K c (f j)
  | 0, X, Y, f => by
      have h0X : IsZero (⨁ X) :=
        ⟨fun _ ↦ ⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun j ↦ Fin.elim0 j⟩,
          fun _ ↦ ⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun j ↦ Fin.elim0 j⟩⟩
      have h0Y : IsZero (⨁ Y) :=
        ⟨fun _ ↦ ⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun j ↦ Fin.elim0 j⟩,
          fun _ ↦ ⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun j ↦ Fin.elim0 j⟩⟩
      have hiso : IsIso (biproduct.map f) := ⟨0, h0X.eq_of_src _ _, h0Y.eq_of_src _ _⟩
      simp [(contourValuation K c).map_iso _ hiso]
  | m + 1, X, Y, f => by
      have hcs : (contourValuation K c).IsCompSubadditive := isCompSubadditive_contourValuation c
      rw [finBiproductSuccIso_map f,
        (contourValuation K c).map_eq_of_comp_iso_left (finBiproductSuccIso X) _ hcs]
      change contourValuation K c
        (biprod.map (f 0) (biproduct.map fun i : Fin m ↦ f i.succ) ≫
          (finBiproductSuccIso Y).symm.hom) = _
      rw [(contourValuation K c).map_eq_of_comp_iso_right _ (finBiproductSuccIso Y).symm hcs,
        contourValuation_biprod_map, contourValuation_biproduct_map c (fun i : Fin m ↦ f i.succ),
        fin_univ_sup_succ]

/-- On monomorphisms in `TameFunctor K ℓ`, `(contourNorm K c).toValuation` agrees with
`contourValuation K c`. -/
theorem toValuation_contourNorm_of_mono (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y)
    [Mono f] :
    (contourNorm K c).toValuation f = contourValuation K c f := by
  rw [toValuation_eq_of_mono, contourNorm_apply,
    contourValuation_eq_contourNormVal_cokernel_of_mono]

/-- Exact value of `(contourNorm K c).toValuation` on `tameFreeTupleIncl K ℓ hvw`: the maximum of
the coordinate step-function values `δ(v_j, w_j)`. -/
theorem toValuation_tameFreeTupleIncl (c : Contour ℓ) {m : ℕ} {v w : ParamTuple ℓ m}
    (hvw : v ≤ w) :
    (contourNorm K c).toValuation (tameFreeTupleIncl K ℓ hvw) =
      Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(v j) ↑(w j) := by
  have hcs : (contourValuation K c).IsCompSubadditive := isCompSubadditive_contourValuation c
  rw [toValuation_contourNorm_of_mono, tameFreeTupleIncl_eq_biproduct_map hvw, ← Iso.symm_hom,
    (contourValuation K c).map_eq_of_comp_iso_left (tameBiproductFreeOneIso K ℓ w).symm _ hcs,
    (contourValuation K c).map_eq_of_comp_iso_right _ (tameBiproductFreeOneIso K ℓ v) hcs,
    contourValuation_biproduct_map]
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  rw [contourValuation_eq_contourNormVal_cokernel_of_mono, contourNormVal_cokernel_tameFreeOneIncl]

private lemma stepFunction_coe_sup_left (c : Contour ℓ) (a b : ParamPoset ℓ) :
    c.stepFunction ↑a ↑(a ⊔ b) = c.stepFunction ↑a ↑b := by
  rw [ExtParamPoset.coe_sup]
  exact Contour.stepFunction_eq_of_threshold_eq fun t ↦
    ⟨fun h ↦ le_sup_right.trans h, fun h ↦ sup_le (c.le_act_apply ↑a t) h⟩

private lemma stepFunction_coe_sup_right (c : Contour ℓ) (a b : ParamPoset ℓ) :
    c.stepFunction ↑b ↑(a ⊔ b) = c.stepFunction ↑b ↑a := by
  rw [sup_comm, stepFunction_coe_sup_left]

/-- Exact value of `(contourNorm K c).toValuation` on the left join inclusion
`⨁ K(v_j ⊔ v'_j, -) ↪ ⨁ K(v_j, -)`: `sup_j δ(v_j, v'_j)`. -/
theorem toValuation_tameFreeTupleIncl_sup_left (c : Contour ℓ) {m : ℕ} (v v' : ParamTuple ℓ m) :
    (contourNorm K c).toValuation (tameFreeTupleIncl K ℓ (le_sup_left : v ≤ v ⊔ v')) =
      Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(v j) ↑(v' j) := by
  rw [toValuation_tameFreeTupleIncl]
  exact Finset.sup_congr rfl fun j _ ↦ stepFunction_coe_sup_left c (v j) (v' j)

/-- Exact value of `(contourNorm K c).toValuation` on the right join inclusion
`⨁ K(v_j ⊔ v'_j, -) ↪ ⨁ K(v'_j, -)`: `sup_j δ(v'_j, v_j)`. -/
theorem toValuation_tameFreeTupleIncl_sup_right (c : Contour ℓ) {m : ℕ} (v v' : ParamTuple ℓ m) :
    (contourNorm K c).toValuation (tameFreeTupleIncl K ℓ (le_sup_right : v' ≤ v ⊔ v')) =
      Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(v' j) ↑(v j) := by
  rw [toValuation_tameFreeTupleIncl]
  exact Finset.sup_congr rfl fun j _ ↦ stepFunction_coe_sup_right c (v j) (v' j)

end FreeTupleInclusions

/-- Source-errata counterexample to the transposed intermediate inequality in lines 2168–2174 of
`arXiv:2608.14915v1`: for the standard contour in dimension `1` with `m = 1`, `v_0 = 0`, and
`v'_0 = 1`, `N(φ_0) = δ(0, 1) = 1`, which strictly exceeds `max_j δ(v'_j, v_j) = δ(1, 0) = 0`. -/
theorem tameFreeTupleIncl_sup_left_not_le_swapped_stepFunction (K : Type u) [Field K] :
    let c := Contour.standard 1
    let v : ParamTuple 1 1 := fun _ ↦ 0
    let v' : ParamTuple 1 1 := fun _ ↦ ParamPoset.diag 1 1
    (contourNorm K c).toValuation (tameFreeTupleIncl K 1 (le_sup_left : v ≤ v ⊔ v')) = 1 ∧
      (Finset.univ.sup fun j : Fin 1 ↦ c.stepFunction ↑(v' j) ↑(v j)) = 0 ∧
      ¬ ((contourNorm K c).toValuation (tameFreeTupleIncl K 1 (le_sup_left : v ≤ v ⊔ v')) ≤
        Finset.univ.sup fun j : Fin 1 ↦ c.stepFunction ↑(v' j) ↑(v j)) := by
  dsimp only
  rw [toValuation_tameFreeTupleIncl_sup_left]
  have h1 : (Finset.univ.sup fun _ : Fin 1 ↦
      (Contour.standard 1).stepFunction ↑(0 : ParamPoset 1) ↑(ParamPoset.diag 1 1)) = 1 := by
    rw [Finset.univ_unique, Finset.sup_singleton, Contour.stepFunction_standard_coe]
    have hsup : (Finset.univ.sup fun i : Fin 1 ↦ ParamPoset.diag 1 1 i - (0 : ParamPoset 1) i) =
        1 := by rw [Finset.univ_unique, Finset.sup_singleton]; simp
    rw [hsup]; simp
  have h0 : (Finset.univ.sup fun _ : Fin 1 ↦
      (Contour.standard 1).stepFunction ↑(ParamPoset.diag 1 1) ↑(0 : ParamPoset 1)) = 0 := by
    rw [Finset.univ_unique, Finset.sup_singleton]
    exact (Contour.standard 1).stepFunction_eq_zero_of_le (WithTop.coe_le_coe.mpr bot_le)
  exact ⟨h1, h0, by rw [h1, h0]; exact not_le_of_gt zero_lt_one⟩

section ResolutionMap

/-- Resolution object `\mathrm{res}_P(v, w) : Fin 2 ⥤ TameFunctor K ℓ`
associated with an `n × m` matrix `P` and `p = (v, w) ∈ presentationCone ℓ P`, sending
`0 ↦ ⨁_{j=1}^m K(v_j, -)`, `1 ↦ ⨁_{i=1}^n K(w_i, -)`, and `0 ≤ 1` to
`tameFreeTupleHomOfCone K ℓ p.2`. -/
def resMap (K : Type u) [Field K] {ℓ m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    (p : ↥(presentationCone ℓ P)) : Fin 2 ⥤ TameFunctor K ℓ where
  obj
    | ⟨0, _⟩ => tameFreeTuple K ℓ p.1.1
    | ⟨1, _⟩ => tameFreeTuple K ℓ p.1.2
    | ⟨_ + 2, h⟩ => absurd h (by omega)
  map {i j} f :=
    match i, j, f with
    | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 (tameFreeTuple K ℓ p.1.1)
    | ⟨0, _⟩, ⟨1, _⟩, _ => tameFreeTupleHomOfCone K ℓ p.2
    | ⟨1, _⟩, ⟨0, _⟩, f =>
        absurd (Fin.le_def.mp (CategoryTheory.leOfHom f)) (Nat.not_succ_le_zero 0)
    | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 (tameFreeTuple K ℓ p.1.2)
    | ⟨_ + 2, h⟩, _, _ => absurd h (by omega)
    | _, ⟨_ + 2, h⟩, _ => absurd h (by omega)
  map_id
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨_ + 2, h⟩ => absurd h (by omega)
  map_comp {i j k} f g :=
    match i, j, k, f, g with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => (Category.comp_id _).symm
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨1, _⟩, ⟨0, _⟩, _, f, _ =>
        absurd (Fin.le_def.mp (CategoryTheory.leOfHom f)) (Nat.not_succ_le_zero 0)
    | _, ⟨1, _⟩, ⟨0, _⟩, _, g =>
        absurd (Fin.le_def.mp (CategoryTheory.leOfHom g)) (Nat.not_succ_le_zero 0)
    | ⟨_ + 2, h⟩, _, _, _, _ => absurd h (by omega)
    | _, ⟨_ + 2, h⟩, _, _, _ => absurd h (by omega)
    | _, _, ⟨_ + 2, h⟩, _, _ => absurd h (by omega)

@[simp]
theorem resMap_obj_zero (K : Type u) [Field K] {ℓ m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    (p : ↥(presentationCone ℓ P)) :
    (resMap K p).obj 0 = tameFreeTuple K ℓ p.1.1 := rfl

@[simp]
theorem resMap_obj_one (K : Type u) [Field K] {ℓ m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    (p : ↥(presentationCone ℓ P)) :
    (resMap K p).obj 1 = tameFreeTuple K ℓ p.1.2 := rfl

@[simp]
theorem resMap_map_zero_one (K : Type u) [Field K] {ℓ m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    (p : ↥(presentationCone ℓ P)) (f : (0 : Fin 2) ⟶ 1) :
    (resMap K p).map f = tameFreeTupleHomOfCone K ℓ p.2 := rfl

/-- Natural transformation `\mathrm{res}_P(q) ⟶ \mathrm{res}_P(p)` in `Fin 2 ⥤ TameFunctor K ℓ`
induced by coordinatewise dominance `p.1 ≤ q.1` in `presentationCone ℓ P`. -/
def resMapIncl (K : Type u) [Field K] {ℓ m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p q : ↥(presentationCone ℓ P)} (hpq : p.1 ≤ q.1) :
    resMap K q ⟶ resMap K p where
  app
    | ⟨0, _⟩ => tameFreeTupleIncl K ℓ hpq.1
    | ⟨1, _⟩ => tameFreeTupleIncl K ℓ hpq.2
    | ⟨_ + 2, h⟩ => absurd h (by omega)
  naturality {i j} f :=
    match i, j, f with
    | ⟨0, _⟩, ⟨0, _⟩, _ => (Category.id_comp _).trans (Category.comp_id _).symm
    | ⟨0, _⟩, ⟨1, _⟩, _ =>
        (tameFreeTupleIncl_comp_tameFreeTupleHomOfCone p.2 q.2 hpq.1 hpq.2).symm
    | ⟨1, _⟩, ⟨0, _⟩, f =>
        absurd (Fin.le_def.mp (CategoryTheory.leOfHom f)) (Nat.not_succ_le_zero 0)
    | ⟨1, _⟩, ⟨1, _⟩, _ => (Category.id_comp _).trans (Category.comp_id _).symm
    | ⟨_ + 2, h⟩, _, _ => absurd h (by omega)
    | _, ⟨_ + 2, h⟩, _ => absurd h (by omega)

@[simp]
theorem resMapIncl_app_zero (K : Type u) [Field K] {ℓ m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p q : ↥(presentationCone ℓ P)} (hpq : p.1 ≤ q.1) :
    (resMapIncl K hpq).app 0 = tameFreeTupleIncl K ℓ hpq.1 := rfl

@[simp]
theorem resMapIncl_app_one (K : Type u) [Field K] {ℓ m n : ℕ} {P : Matrix (Fin n) (Fin m) K}
    {p q : ↥(presentationCone ℓ P)} (hpq : p.1 ≤ q.1) :
    (resMapIncl K hpq).app 1 = tameFreeTupleIncl K ℓ hpq.2 := rfl

/-- Exact arrow-valuation formula `N(φ_0, φ_1) = N(φ_0) + N(φ_1)` on `resMapIncl K hpq`. -/
theorem toValuation_arrow_resMapIncl {K : Type u} [Field K] {ℓ m n : ℕ} (c : Contour ℓ)
    {P : Matrix (Fin n) (Fin m) K} {p q : ↥(presentationCone ℓ P)} (hpq : p.1 ≤ q.1) :
    (contourNorm K c).toValuation.arrow (resMapIncl K hpq) =
      (Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(p.1.1 j) ↑(q.1.1 j)) +
        (Finset.univ.sup fun i : Fin n ↦ c.stepFunction ↑(p.1.2 i) ↑(q.1.2 i)) := by
  rw [Valuation.arrow_apply, resMapIncl_app_zero, resMapIncl_app_one]
  exact congrArg₂ (· + ·)
    (toValuation_tameFreeTupleIncl c hpq.1) (toValuation_tameFreeTupleIncl c hpq.2)

/-- Sharp intermediate join-span bound from the proof of Proposition 10.3 (lines 2171–2182):
`d_N(\mathrm{res}_P(p), \mathrm{res}_P(q))` is bounded by the sum of coordinatewise suprema of
step-function values. -/
theorem dist_resMap_le_sup_add_sup {K : Type u} [Field K] {ℓ m n : ℕ} (c : Contour ℓ)
    {P : Matrix (Fin n) (Fin m) K} (p q : ↥(presentationCone ℓ P)) :
    (contourNorm K c).toValuation.arrow.dist (resMap K p) (resMap K q) ≤
      ((Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(p.1.1 j) ↑(q.1.1 j)) +
        (Finset.univ.sup fun i : Fin n ↦ c.stepFunction ↑(p.1.2 i) ↑(q.1.2 i))) +
      ((Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(q.1.1 j) ↑(p.1.1 j)) +
        (Finset.univ.sup fun i : Fin n ↦ c.stepFunction ↑(q.1.2 i) ↑(p.1.2 i))) := by
  let r : ↥(presentationCone ℓ P) := ⟨p.1 ⊔ q.1, presentationCone_sup_mem p.2 q.2⟩
  let φ : resMap K r ⟶ resMap K p := resMapIncl K (le_sup_left : p.1 ≤ r.1)
  let ψ : resMap K r ⟶ resMap K q := resMapIncl K (le_sup_right : q.1 ≤ r.1)
  let ω := (contourNorm K c).toValuation.arrow
  have hzig : ω.dist (resMap K p) (resMap K q) ≤ ω φ + ω ψ := by
    simpa [ω, add_assoc] using ω.dist_le_cost (.bwd φ (.fwd ψ (.nil (resMap K q))))
  have hφ : ω φ =
      (Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(p.1.1 j) ↑(q.1.1 j)) +
        (Finset.univ.sup fun i : Fin n ↦ c.stepFunction ↑(p.1.2 i) ↑(q.1.2 i)) := by
    dsimp only [ω, φ, r]
    rw [Valuation.arrow_apply, resMapIncl_app_zero, resMapIncl_app_one]
    exact congrArg₂ (· + ·)
      (toValuation_tameFreeTupleIncl_sup_left c p.1.1 q.1.1)
      (toValuation_tameFreeTupleIncl_sup_left c p.1.2 q.1.2)
  have hψ : ω ψ =
      (Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(q.1.1 j) ↑(p.1.1 j)) +
        (Finset.univ.sup fun i : Fin n ↦ c.stepFunction ↑(q.1.2 i) ↑(p.1.2 i)) := by
    dsimp only [ω, ψ, r]
    rw [Valuation.arrow_apply, resMapIncl_app_zero, resMapIncl_app_one]
    exact congrArg₂ (· + ·)
      (toValuation_tameFreeTupleIncl_sup_right c p.1.1 q.1.1)
      (toValuation_tameFreeTupleIncl_sup_right c p.1.2 q.1.2)
  exact hzig.trans_eq (congrArg₂ (· + ·) hφ hψ)

private lemma sup_le_sum_fin {k : ℕ} (g : Fin k → ℝ≥0∞) :
    Finset.univ.sup g ≤ ∑ j : Fin k, g j :=
  Finset.sup_le fun _ hj ↦ Finset.single_le_sum (fun _ _ ↦ bot_le) hj

/-- Proposition 10.3: for every contour `c` and `n × m` matrix `P` over `K`,
`\mathrm{res}_P` is `1`-Lipschitz with respect to `c.pairTupleDist` and
`(contourNorm K c).toValuation.arrow.dist`. -/
theorem dist_resMap_le {K : Type u} [Field K] {ℓ m n : ℕ} (c : Contour ℓ)
    {P : Matrix (Fin n) (Fin m) K} (p q : ↥(presentationCone ℓ P)) :
    (contourNorm K c).toValuation.arrow.dist (resMap K p) (resMap K q) ≤
      c.pairTupleDist p.1 q.1 := by
  refine (dist_resMap_le_sup_add_sup c p q).trans ?_
  have hm₁ := sup_le_sum_fin fun j : Fin m ↦ c.stepFunction ↑(p.1.1 j) ↑(q.1.1 j)
  have hn₁ := sup_le_sum_fin fun i : Fin n ↦ c.stepFunction ↑(p.1.2 i) ↑(q.1.2 i)
  have hm₂ := sup_le_sum_fin fun j : Fin m ↦ c.stepFunction ↑(q.1.1 j) ↑(p.1.1 j)
  have hn₂ := sup_le_sum_fin fun i : Fin n ↦ c.stepFunction ↑(q.1.2 i) ↑(p.1.2 i)
  calc
    ((Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(p.1.1 j) ↑(q.1.1 j)) +
        (Finset.univ.sup fun i : Fin n ↦ c.stepFunction ↑(p.1.2 i) ↑(q.1.2 i))) +
      ((Finset.univ.sup fun j : Fin m ↦ c.stepFunction ↑(q.1.1 j) ↑(p.1.1 j)) +
        (Finset.univ.sup fun i : Fin n ↦ c.stepFunction ↑(q.1.2 i) ↑(p.1.2 i)))
      ≤ ((∑ j : Fin m, c.stepFunction ↑(p.1.1 j) ↑(q.1.1 j)) +
          (∑ i : Fin n, c.stepFunction ↑(p.1.2 i) ↑(q.1.2 i))) +
        ((∑ j : Fin m, c.stepFunction ↑(q.1.1 j) ↑(p.1.1 j)) +
          (∑ i : Fin n, c.stepFunction ↑(q.1.2 i) ↑(p.1.2 i))) :=
        add_le_add (add_le_add hm₁ hn₁) (add_le_add hm₂ hn₂)
    _ = ((∑ j : Fin m, c.stepFunction ↑(p.1.1 j) ↑(q.1.1 j)) +
          (∑ j : Fin m, c.stepFunction ↑(q.1.1 j) ↑(p.1.1 j))) +
        ((∑ i : Fin n, c.stepFunction ↑(p.1.2 i) ↑(q.1.2 i)) +
          (∑ i : Fin n, c.stepFunction ↑(q.1.2 i) ↑(p.1.2 i))) := by ac_rfl
    _ = (∑ j : Fin m, c.symmDist ↑(p.1.1 j) ↑(q.1.1 j)) +
          (∑ i : Fin n, c.symmDist ↑(p.1.2 i) ↑(q.1.2 i)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; rfl
    _ = c.pairTupleDist p.1 q.1 := rfl

/-- Proposition 10.3 stated directly for any simple norm `N` via `inducedContour hN`. -/
theorem dist_resMap_le_of_isSimpleNorm {K : Type u} [Field K] {ℓ m n : ℕ}
    {N : AbelianNorm (TameFunctor K ℓ)} (hN : IsSimpleNorm N) {P : Matrix (Fin n) (Fin m) K}
    (p q : ↥(presentationCone ℓ P)) :
    N.toValuation.arrow.dist (resMap K p) (resMap K q) ≤
      (inducedContour hN).pairTupleDist p.1 q.1 := by
  simpa only [contourNorm_inducedContour hN] using dist_resMap_le (inducedContour hN) p q

end ResolutionMap

section CokerResolution

/-- Composite map `\mathrm{coker} ∘ \mathrm{res}_P : \mathcal{S}_P → \mathrm{tame}([0, ∞)^ℓ,
\mathrm{vec}_K)` sending `p ∈ presentationCone ℓ P` to the cokernel of
`\mathrm{res}_P(p)`. -/
def cokerResMap (K : Type u) [Field K] {ℓ m n : ℕ} (P : Matrix (Fin n) (Fin m) K)
    (p : ↥(presentationCone ℓ P)) : TameFunctor K ℓ :=
  (arrowCokernelFunctor (TameFunctor K ℓ)).obj (resMap K p)

lemma cokerResMap_def (K : Type u) [Field K] {ℓ m n : ℕ} (P : Matrix (Fin n) (Fin m) K)
    (p : ↥(presentationCone ℓ P)) :
    cokerResMap K P p = (arrowCokernelFunctor (TameFunctor K ℓ)).obj (resMap K p) := rfl

/-- Canonical isomorphism `cokerResMap K P p ≅ cokernel (tameFreeTupleHomOfCone K ℓ p.2)`. -/
def cokerResMapIsoCokernel (K : Type u) [Field K] {ℓ m n : ℕ} (P : Matrix (Fin n) (Fin m) K)
    (p : ↥(presentationCone ℓ P)) :
    cokerResMap K P p ≅ cokernel (tameFreeTupleHomOfCone K ℓ p.2) :=
  Iso.refl _

/-- Corollary 10.4: for every contour `c` and `n × m` matrix `P` over `K`, the
composite `\mathrm{coker} ∘ \mathrm{res}_P` is `1`-Lipschitz from `(presentationCone ℓ P,
c.pairTupleDist)` to `(TameFunctor K ℓ, (contourNorm K c).toValuation.dist)`. -/
theorem dist_cokerResMap_le {K : Type u} [Field K] {ℓ m n : ℕ} (c : Contour ℓ)
    {P : Matrix (Fin n) (Fin m) K} (p q : ↥(presentationCone ℓ P)) :
    (contourNorm K c).toValuation.dist (cokerResMap K P p) (cokerResMap K P q) ≤
      c.pairTupleDist p.1 q.1 :=
  (Valuation.dist_arrowCokernelFunctor_le (contourNorm K c).toValuation
    (contourNorm K c).toValuation_isPushoutNonExpansive
    (contourNorm K c).toValuation_isCompSubadditive (resMap K p) (resMap K q)).trans
    (dist_resMap_le c p q)

/-- Corollary 10.4 stated directly for any simple norm `N` via `inducedContour hN`. -/
theorem dist_cokerResMap_le_of_isSimpleNorm {K : Type u} [Field K] {ℓ m n : ℕ}
    {N : AbelianNorm (TameFunctor K ℓ)} (hN : IsSimpleNorm N) {P : Matrix (Fin n) (Fin m) K}
    (p q : ↥(presentationCone ℓ P)) :
    N.toValuation.dist (cokerResMap K P p) (cokerResMap K P q) ≤
      (inducedContour hN).pairTupleDist p.1 q.1 := by
  simpa only [contourNorm_inducedContour hN] using dist_cokerResMap_le (inducedContour hN) p q

/-- Betti-support and total-Betti bounds for `cokerResMap K P p` in terms of `p = (v, w) ∈ S_P`. -/
theorem betti_bounds_cokerResMap {K : Type u} [Field K] {ℓ m n : ℕ}
    (P : Matrix (Fin n) (Fin m) K) (p : ↥(presentationCone ℓ P)) :
    ↑(betti0 (cokerResMap K P p)).support ⊆ Set.range p.1.2 ∧
      ↑(betti1 (cokerResMap K P p)).support ⊆ Set.range p.1.1 ∧
      totalBetti0 (cokerResMap K P p) ≤ n ∧
      totalBetti1 (cokerResMap K P p) ≤ m := by
  classical
  obtain ⟨h₀, h₁, hb₀, hb₁⟩ :=
    betti_bounds_of_cokernel_cone p.2 (cokerResMapIsoCokernel K P p).symm
  exact ⟨fun _ hx ↦ by simpa using Finset.mem_image.mp (h₀ hx),
    fun _ hx ↦ by simpa using Finset.mem_image.mp (h₁ hx), hb₀, hb₁⟩

/-- Every tame functor `X` with `supp(β₀ X) ⊆ D` and `supp(β₁ X) ⊆ D` is isomorphic to
`cokerResMap K P p` for some matrix `P` of size `totalBetti0 X × totalBetti1 X` and
`p ∈ presentationCone ℓ P` with `p.1 ∈ presentationConeIn D P`. -/
theorem exists_cokerResMap_of_betti_subset {K : Type u} [Field K] {ℓ : ℕ}
    {D : Set (ParamPoset ℓ)} (X : TameFunctor K ℓ)
    (h₀ : (↑(betti0 X).support : Set (ParamPoset ℓ)) ⊆ D)
    (h₁ : (↑(betti1 X).support : Set (ParamPoset ℓ)) ⊆ D) :
    ∃ (P : Matrix (Fin (totalBetti0 X)) (Fin (totalBetti1 X)) K)
      (p : ↥(presentationCone ℓ P)),
      p.1 ∈ presentationConeIn D P ∧ Nonempty (cokerResMap K P p ≅ X) := by
  obtain ⟨P, p, hp, hr₁, hr₂, ⟨e⟩⟩ := exists_minimal_cone_cokernel X
  exact ⟨P, ⟨p, hp⟩, ⟨hp, fun j ↦ h₁ (hr₁ ⟨j, rfl⟩), fun i ↦ h₀ (hr₂ ⟨i, rfl⟩)⟩,
    ⟨cokerResMapIsoCokernel K P ⟨p, hp⟩ ≪≫ e⟩⟩

end CokerResolution

end Papers.arxiv_2608_14915.Persistence

end
