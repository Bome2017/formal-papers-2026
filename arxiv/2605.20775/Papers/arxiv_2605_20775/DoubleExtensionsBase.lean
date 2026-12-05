module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.Defs

/-!
# Central Extensions, Almost Semi-Direct Products, and Shared Double-Extension Carrier

Formalization of Sections 4.1–4.2 and the unified double-extension carrier of Saïd Benayadi,
Sofiane Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and
Properties* (`arXiv:2605.20775`):

- Structural bridge lemmas between pseudo-Euclidean Novikov superalgebras and left-Leibniz
  `L`-superalgebras, plus nilpotency-series comparison
  (`doubleExt_nilpotentSeries_eq_leftLowerSeries`).
- Section 4.1: central extensions `(A ⊕ K e, ⋄)` (`centralExtGrading`, `centralExtMul`,
  `IsCentralExtCocycle`, `centralExt_isLeftLeibniz_and_isL_iff`, `Eq. \eqref{con-left}`).
- Section 4.2: almost semi-direct products `(K d ⊕ A, •̄)` (`almostSemiDirectGrading`,
  `almostSemiDirectMul`, `IsAlmostSemiDirectContext`, `almostSemiDirect_isLeftLeibniz_and_isL_iff`,
  `Eq. \eqref{produit-semi}`).
- Shared double-extension carrier `K × B × K`, grading `doubleExtGrading`, generators
  `doubleExtD`/`doubleExtE`, inclusion `doubleExtInlB`, projection `doubleExtProjB`, bilinear form
  `doubleExtForm`, unified central cocycle `doubleExtCentralForm`, and base-nilpotency descent
  `isNilpotentSuper_of_doubleExt_nilpotent`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Sections 4.1–4.2 (lines
  1843–1907) and shared bilinear-form / cocycle structure for Section 4.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

private lemma eq_zero_of_eq_neg {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) :
    a = 0 := by
  have h2 : (2 : K) * a = 0 := by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma eq_zero_of_eq_neg_mod {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] {x : V} (h : x = -x) : x = 0 := by
  have h2 : (2 : K) • x = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma map_units_smul' {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (u : ℤˣ) (x : V) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_eq_zero_of_isLeftLeibniz_and_isL {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (u v w : A) : mul (mul u v) w = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → mul (mul a b) w = 0 :=
    fun ha hb ↦ by
      rw [((isLeftLeibnizSuper_iff 𝒜).mp hL).2 _ _ _ _ ha hb w,
        ((isLSuper_iff 𝒜).mp hLs).2 _ _ _ _ ha hb w, sub_self]
  rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
  simp only [map_add, LinearMap.add_apply, hhom (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _), add_zero]

/-- In any left-Leibniz `L`-superalgebra, the full nilpotent series coincides with the shifted
left lower series: `A_{n+1} = A^{(n)}`. -/
theorem doubleExt_nilpotentSeries_eq_leftLowerSeries {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {m : A →ₗ[K] A →ₗ[K] A} (hL : IsLeftLeibnizSuper 𝒜 m) (hLs : IsLSuper 𝒜 m) (n : ℕ) :
    nilpotentSeries m (n + 1) = leftLowerSeries m n := by
  have hm0 := mul_eq_zero_of_isLeftLeibniz_and_isL hL hLs
  have hmono : ∀ a b : ℕ, a ≤ b → leftLowerSeries m b ≤ leftLowerSeries m a := by
    have hstep : ∀ k : ℕ, leftLowerSeries m (k + 1) ≤ leftLowerSeries m k := fun k ↦ by
      induction k with
      | zero => rw [leftLowerSeries_zero]; exact le_top
      | succ r ih =>
        rw [leftLowerSeries_succ, leftLowerSeries_succ, mulSubmodule_le_iff]
        exact fun _ _ _ hy ↦ mul_mem_mulSubmodule trivial (ih (by rwa [leftLowerSeries_succ]))
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans (hstep k) ih
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [nilpotentSeries_one, leftLowerSeries_zero]
    | k + 1 =>
      rw [nilpotentSeries_add_two, leftLowerSeries_succ]
      refine le_antisymm (iSup_le fun i ↦ ?_) (le_iSup_of_le ⟨0, Nat.zero_lt_succ k⟩
        (by rw [zero_add, Nat.sub_zero, nilpotentSeries_one, ih k (by omega)]))
      by_cases hi : i.1 = 0
      · rw [hi, zero_add, Nat.sub_zero, nilpotentSeries_one, ih k (by omega)]
      · rw [ih i.1 (by omega), mulSubmodule_le_iff]; intro x hx y _
        have hx1 : x ∈ mulSubmodule m ⊤ ⊤ := by
          simpa [leftLowerSeries_succ, leftLowerSeries_zero] using
            hmono 1 i.1 (Nat.pos_of_ne_zero hi) hx
        have hker : mulSubmodule m ⊤ ⊤ ≤ LinearMap.ker (m.flip y) :=
          mulSubmodule_le_iff.mpr fun u _ v _ ↦ hm0 u v y
        have hxy : m x y = 0 := hker hx1
        rw [hxy]; exact zero_mem _

/-- A left-Leibniz `L`-superalgebra is automatically a Novikov superalgebra. -/
theorem doubleExt_isNovikovSuper_of_isLeftLeibniz_and_isL {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul) :
    IsNovikovSuper 𝒜 mul := by
  have h0 := mul_eq_zero_of_isLeftLeibniz_and_isL hL hLs
  have hhom := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  rw [isNovikovSuper_iff, isLeftSymmSuper_iff, isRSuper_iff]
  refine ⟨⟨hhom, fun i j u v hu hv w ↦ ?_⟩, ⟨hhom, fun _ _ _ _ _ _ w ↦ by simp [h0]⟩⟩
  simp only [LinearMap.mulAssociator_apply, h0, zero_sub, smul_neg,
    ((isLSuper_iff 𝒜).mp hLs).2 i j u v hu hv w]

/-- Every pseudo-Euclidean Novikov superalgebra over a characteristic-zero field is a left-Leibniz
`L`-superalgebra (Proposition `\ref{Pr1}` direction needed for double extensions). -/
theorem doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov {K A : Type*} [Field K]
    [CharZero K] [AddCommGroup A] [Module K A] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {form : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p form mul) :
    IsLeftLeibnizSuper 𝒜 mul ∧ IsLSuper 𝒜 mul := by
  have ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  have ⟨_, hSymm, hNd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have ⟨hLS, hR⟩ := (isNovikovSuper_iff 𝒜).mp hNov
  have ⟨hhom, hLS'⟩ := (isLeftSymmSuper_iff 𝒜).mp hLS
  have hR' := ((isRSuper_iff 𝒜).mp hR).2
  have hSymm' := isSuperSymmForm_iff.mp hSymm
  have hSkew' := (isLeftMulSkew_iff 𝒜).mp hSkew
  have h0hom : ∀ {i j k l : ZMod 2} {u v w z : A},
      u ∈ 𝒜 i → v ∈ 𝒜 j → w ∈ 𝒜 k → z ∈ 𝒜 l → form (mul (mul u v) w) z = 0 := by
    intro i j k l u v w z hu hv hw hz
    have huv : mul u v ∈ 𝒜 (i + j) := by simpa using hhom hu hv
    have huz : mul u z ∈ 𝒜 (i + l) := by simpa using hhom hu hz
    have huw : mul u w ∈ 𝒜 (i + k) := by simpa using hhom hu hw
    have huzv : mul (mul u z) v ∈ 𝒜 (i + l + j) := by simpa using hhom huz hv
    have h6 : form v (mul (mul u w) z) = -(koszulSign (i + k) j • form (mul (mul u w) v) z) := by
      have h := congrArg (fun a ↦ -(koszulSign (i + k) j • a)) (hSkew' _ _ _ _ huw hv z)
      simpa only [smul_neg, neg_neg, smul_smul, koszulSign_mul_self, one_smul] using h.symm
    have hchain : form (mul (mul u v) w) z = -form (mul (mul u v) w) z := by
      conv_lhs =>
        rw [hSkew' _ _ _ _ huv hw z, hR' _ _ _ _ hv hz u, map_units_smul',
          hSymm' _ _ _ _ huzv hw, hSkew' _ _ _ _ huz hv w, hR' _ _ _ _ hz hw u, map_units_smul',
          h6, hR' _ _ _ _ hw hv u, map_units_smul', LinearMap.smul_apply]
      simp only [smul_neg, neg_neg, smul_smul]
      have hs : koszulSign (i + j) k * (koszulSign j l * (koszulSign (i + l + j) k *
          (koszulSign (i + l) j * (koszulSign l k * (koszulSign (i + k) j * koszulSign k j))))) =
          1 := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;>
          rcases eq_zero_or_eq_one l with rfl | rfl <;> decide
      rw [hs, one_smul]
    exact eq_zero_of_eq_neg hchain
  have hmul0 : ∀ u v w : A, mul (mul u v) w = 0 := fun u v w ↦ hNd.1 _ fun z ↦ by
    rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v,
      ← proj_zero_add_proj_one 𝒜 w, ← proj_zero_add_proj_one 𝒜 z]
    simp only [map_add, LinearMap.add_apply,
      h0hom (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _), add_zero]
  have hLs' : ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w,
      mul u (mul v w) = koszulSign i j • mul v (mul u w) := fun i j u v hu hv w ↦ by
    have h := hLS' i j u v hu hv w
    simpa only [LinearMap.mulAssociator_apply, hmul0, zero_sub, smul_neg, neg_inj] using h
  exact ⟨(isLeftLeibnizSuper_iff 𝒜).mpr ⟨hhom, fun i j u v hu hv w ↦ by
    rw [hmul0, hLs' i j u v hu hv w, sub_self]⟩, (isLSuper_iff 𝒜).mpr ⟨hhom, hLs'⟩⟩

/-- Shared bilinear helper: for `z ∈ ℬ 0` in a pseudo-Euclidean Novikov superalgebra,
`⟨z, u • v⟩ = -⟨u • z, v⟩`. -/
theorem doubleExt_form_even_mul {K B : Type*} [Field K] [AddCommGroup B] [Module K B]
    {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ] {p : ZMod 2}
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul) {z : B} (hz : z ∈ ℬ 0) (u v : B) :
    form z (mul u v) = -form (mul u z) v := by
  have ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN
  have hSymm := isSuperSymmForm_iff.mp (isPseudoEuclideanSuperspace_iff.mp hPE).2.1
  have hhom := ((isLeftSymmSuper_iff ℬ).mp ((isNovikovSuper_iff ℬ).mp hNov).1).1
  have hSkew' := (isLeftMulSkew_iff ℬ).mp hSkew
  have hcell : ∀ {i j : ZMod 2} {a b : B}, a ∈ ℬ i → b ∈ ℬ j →
      form z (mul a b) = -form (mul a z) b := fun ha hb ↦ by
    rw [hSymm _ _ _ _ (by simpa using hhom ha hb) hz, koszulSign_zero_right, one_smul,
      hSkew' _ _ _ _ ha hb z, hSymm _ _ _ _ (by simpa using hhom ha hz) hb, smul_smul,
      koszulSign_mul_self, one_smul]
  rw [← proj_zero_add_proj_one ℬ u, ← proj_zero_add_proj_one ℬ v]
  simp only [map_add, LinearMap.add_apply, hcell (proj_mem ℬ _ _) (proj_mem ℬ _ _)]; ring

/-- Shared bilinear helper: for `z ∈ ℬ 0` and supersymmetric `form`, `⟨z, u⟩ = ⟨u, z⟩`. -/
theorem doubleExt_form_even_symm {K B : Type*} [Field K] [AddCommGroup B] [Module K B]
    {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B}
    (hSymm : IsSuperSymmForm ℬ form) {z : B} (hz : z ∈ ℬ 0) (u : B) : form z u = form u z := by
  have hS := isSuperSymmForm_iff.mp hSymm
  rw [← proj_zero_add_proj_one ℬ u, map_add, map_add, LinearMap.add_apply,
    hS 0 0 _ _ (proj_mem ℬ 0 u) hz, hS 1 0 _ _ (proj_mem ℬ 1 u) hz]; simp

/-! ### Central extensions and almost semi-direct products (Sections 4.1–4.2) -/

section CentralAndSemiDirect

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Superspace grading on `A × K` (`A ⊕ K e`) where the central generator `e` has parity `p_e`. -/
def centralExtGrading (𝒜 : ZMod 2 → Submodule K A) (p_e i : ZMod 2) : Submodule K (A × K) where
  carrier := {x | x.1 ∈ 𝒜 i ∧ (p_e ≠ i → x.2 = 0)}
  zero_mem' := ⟨zero_mem _, fun _ ↦ rfl⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun h ↦ by simp [hx.2 h, hy.2 h]⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, fun h ↦ by simp [hx.2 h]⟩

@[simp] theorem mem_centralExtGrading_iff {𝒜 : ZMod 2 → Submodule K A} {p_e i : ZMod 2}
    {x : A × K} : x ∈ centralExtGrading 𝒜 p_e i ↔ x.1 ∈ 𝒜 i ∧ (p_e ≠ i → x.2 = 0) := Iff.rfl

/-- Computable internal `ZMod 2`-decomposition on `A × K` along `centralExtGrading 𝒜 p_e`. -/
@[instance_reducible]
def decompositionCentralExtGrading (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (p_e : ZMod 2) : DirectSum.Decomposition (centralExtGrading 𝒜 p_e) :=
  let pr (i : ZMod 2) : A × K →ₗ[K] ↥(centralExtGrading 𝒜 p_e i) :=
    { toFun := fun x ↦ ⟨(proj 𝒜 i x.1, if p_e = i then x.2 else 0),
        ⟨proj_mem 𝒜 i x.1, fun h ↦ by simp [h]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (by split_ifs <;> simp))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_smul _ _ _) (by split_ifs <;> simp)) }
  DirectSum.Decomposition.ofLinearMap (centralExtGrading 𝒜 p_e)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(centralExtGrading 𝒜 p_e i)) 0).comp (pr 0) +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(centralExtGrading 𝒜 p_e i)) 1).comp (pr 1))
    (LinearMap.ext fun x ↦ Prod.ext (by simp [pr]) (by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, pr]
      change (if p_e = 0 then x.2 else 0) + (if p_e = 1 then x.2 else 0) = x.2
      rcases eq_zero_or_eq_one p_e with rfl | rfl <;> simp))
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hsame : pr i y.1 = y := Subtype.ext (Prod.ext (proj_of_mem_same 𝒜 y.2.1) (by
        change (if p_e = i then y.1.2 else 0) = y.1.2; by_cases h : p_e = i <;> simp [h, y.2.2]))
      have hne : ∀ {j : ZMod 2}, i ≠ j → pr j y.1 = 0 := fun {j} hij ↦
        Subtype.ext (Prod.ext (proj_of_mem_ne 𝒜 y.2.1 hij) (by
          change (if p_e = j then y.1.2 else 0) = 0
          split_ifs with h
          · exact y.2.2 (h ▸ hij.symm)
          · rfl))
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [hsame, hne (by decide), map_zero, add_zero]
      · rw [hne (by decide), hsame, map_zero, zero_add])

/-- Central extension product `(u + α e) ⋄ (v + β e) = u • v + μ(u, v) e` on `A × K`. -/
def centralExtMul (mul : A →ₗ[K] A →ₗ[K] A) (μ : LinearMap.BilinForm K A) :
    (A × K) →ₗ[K] (A × K) →ₗ[K] (A × K) :=
  LinearMap.mk₂ K (fun x y ↦ (mul x.1 y.1, μ x.1 y.1))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))

@[simp] theorem centralExtMul_apply (mul : A →ₗ[K] A →ₗ[K] A) (μ : LinearMap.BilinForm K A)
    (x y : A × K) : centralExtMul mul μ x y = (mul x.1 y.1, μ x.1 y.1) := by rfl

/-- Cocycle condition `Eq. \eqref{con-left}` for a central extension by `μ`. -/
def IsCentralExtCocycle (𝒜 : ZMod 2 → Submodule K A) (mul : A →ₗ[K] A →ₗ[K] A)
    (μ : LinearMap.BilinForm K A) : Prop :=
  (∀ u v w : A, μ (mul u v) w = 0) ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      μ u (mul v w) = koszulSign i j • μ v (mul u w)

@[simp] theorem isCentralExtCocycle_iff {𝒜 : ZMod 2 → Submodule K A} {mul : A →ₗ[K] A →ₗ[K] A}
    {μ : LinearMap.BilinForm K A} :
    IsCentralExtCocycle 𝒜 mul μ ↔
      (∀ u v w : A, μ (mul u v) w = 0) ∧
        ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
          μ u (mul v w) = koszulSign i j • μ v (mul u w) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 hu hv w⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ hu hv w ↦ h2 _ _ _ _ hu hv w⟩⟩

/-- Section 4.1 (`Eq. \eqref{con-left}`): `(A ⊕ K e, ⋄)` is a left-Leibniz `L`-superalgebra iff
`μ` satisfies `IsCentralExtCocycle`. -/
theorem centralExt_isLeftLeibniz_and_isL_iff {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p_e : ZMod 2} {mul : A →ₗ[K] A →ₗ[K] A}
    {μ : LinearMap.BilinForm K A} (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (hμ : IsHomogeneousForm 𝒜 p_e μ) :
    (IsLeftLeibnizSuper (centralExtGrading 𝒜 p_e) (centralExtMul mul μ) ∧
      IsLSuper (centralExtGrading 𝒜 p_e) (centralExtMul mul μ)) ↔
      IsCentralExtCocycle 𝒜 mul μ := by
  have hhomA := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  have hLsA := ((isLSuper_iff 𝒜).mp hLs).2
  have hhom : IsHomogeneousBilinearMap (centralExtGrading 𝒜 p_e) 0 (centralExtMul mul μ) :=
    fun _ _ _ _ hx hy ↦ ⟨hhomA hx.1 hy.1,
      fun hne ↦ (isHomogeneousForm_iff.mp hμ) _ _ _ _ hx.1 hy.1 (by simpa using hne.symm)⟩
  constructor
  · rintro ⟨hL', hLs'⟩
    let _ := decompositionCentralExtGrading 𝒜 p_e
    have h0 := mul_eq_zero_of_isLeftLeibniz_and_isL hL' hLs'
    refine ⟨fun u v w ↦ by simpa using congrArg Prod.snd (h0 (u, 0) (v, 0) (w, 0)),
      fun i j u v hu hv w ↦ ?_⟩
    simpa using congrArg Prod.snd (((isLSuper_iff _).mp hLs').2 i j (u, 0) (v, 0)
      ⟨hu, fun _ ↦ rfl⟩ ⟨hv, fun _ ↦ rfl⟩ (w, 0))
  · rintro ⟨hμ1, hμ2⟩
    have hLs' : IsLSuper (centralExtGrading 𝒜 p_e) (centralExtMul mul μ) :=
      (isLSuper_iff _).mpr ⟨hhom, fun i j x y hx hy z ↦
        Prod.ext (hLsA i j x.1 y.1 hx.1 hy.1 z.1) (hμ2 hx.1 hy.1 z.1)⟩
    refine ⟨(isLeftLeibnizSuper_iff _).mpr ⟨hhom, fun i j x y hx hy z ↦ ?_⟩, hLs'⟩
    rw [((isLSuper_iff _).mp hLs').2 i j x y hx hy z, sub_self]
    exact Prod.ext (mul_eq_zero_of_isLeftLeibniz_and_isL hL hLs x.1 y.1 z.1) (hμ1 x.1 y.1 z.1)

/-- Superspace grading on `K × A` (`K d ⊕ A`) where `d` has parity `p_d`. -/
def almostSemiDirectGrading (𝒜 : ZMod 2 → Submodule K A) (p_d i : ZMod 2) :
    Submodule K (K × A) where
  carrier := {x | (p_d ≠ i → x.1 = 0) ∧ x.2 ∈ 𝒜 i}
  zero_mem' := ⟨fun _ ↦ rfl, zero_mem _⟩
  add_mem' hx hy := ⟨fun h ↦ by simp [hx.1 h, hy.1 h], add_mem hx.2 hy.2⟩
  smul_mem' r _ hx := ⟨fun h ↦ by simp [hx.1 h], Submodule.smul_mem _ r hx.2⟩

@[simp] theorem mem_almostSemiDirectGrading_iff {𝒜 : ZMod 2 → Submodule K A} {p_d i : ZMod 2}
    {x : K × A} : x ∈ almostSemiDirectGrading 𝒜 p_d i ↔ (p_d ≠ i → x.1 = 0) ∧ x.2 ∈ 𝒜 i := Iff.rfl

/-- Computable internal `ZMod 2`-decomposition on `K × A` along `almostSemiDirectGrading 𝒜 p_d`. -/
@[instance_reducible]
def decompositionAlmostSemiDirectGrading (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (p_d : ZMod 2) : DirectSum.Decomposition (almostSemiDirectGrading 𝒜 p_d) :=
  let _ := decompositionCentralExtGrading 𝒜 p_d
  have h : almostSemiDirectGrading 𝒜 p_d =
      comapGrading (centralExtGrading 𝒜 p_d) (LinearEquiv.prodComm K K A) := by
    funext i; ext x; simp [and_comm]
  h ▸ instDecompositionComapGrading (centralExtGrading 𝒜 p_d) (LinearEquiv.prodComm K K A)

/-- Almost semi-direct product on `K × A` (`K d ⊕ A`) defined by `(D, ξ, b₀, lam)`:
`(α, u) •̄ (β, v) = (α * β * lam, (α * β) • b₀ + α • D v + β • ξ u + u • v)`. -/
def almostSemiDirectMul (mul : A →ₗ[K] A →ₗ[K] A) (D ξ : A →ₗ[K] A) (b₀ : A) (lam : K) :
    (K × A) →ₗ[K] (K × A) →ₗ[K] (K × A) :=
  LinearMap.mk₂ K
    (fun x y ↦ (x.1 * y.1 * lam, (x.1 * y.1) • b₀ + x.1 • D y.2 + y.1 • ξ x.2 + mul x.2 y.2))
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.fst_add]; ring) (by
      simp only [Prod.fst_add, Prod.snd_add, add_mul, add_smul, map_add, LinearMap.add_apply,
        smul_add]; abel))
    (fun r x y ↦ Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul]; ring) (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc, mul_smul, map_smul,
        LinearMap.smul_apply, smul_add, smul_comm r y.1]))
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.fst_add]; ring) (by
      simp only [Prod.fst_add, Prod.snd_add, mul_add, add_smul, map_add, smul_add]; abel))
    (fun r x y ↦ Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul]; ring) (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm x.1 r y.1, mul_smul,
        map_smul, smul_add, smul_comm x.1 r]))

@[simp] theorem almostSemiDirectMul_apply (mul : A →ₗ[K] A →ₗ[K] A) (D ξ : A →ₗ[K] A)
    (b₀ : A) (lam : K) (x y : K × A) :
    almostSemiDirectMul mul D ξ b₀ lam x y =
      (x.1 * y.1 * lam, (x.1 * y.1) • b₀ + x.1 • D y.2 + y.1 • ξ x.2 + mul x.2 y.2) := by rfl

/-- Compatibility system `Eq. \eqref{produit-semi}` defining a context of almost semi-direct
product of a left-Leibniz `L`-superalgebra by `K d` of parity `p_d` (over `char K ≠ 2`). -/
structure IsAlmostSemiDirectContext (𝒜 : ZMod 2 → Submodule K A) (p_d : ZMod 2)
    (mul : A →ₗ[K] A →ₗ[K] A) (D ξ : A →ₗ[K] A) (b₀ : A) (lam : K) : Prop where
  /-- `ξ(u • v) = 0`. -/
  ξ_mul : ∀ u v : A, ξ (mul u v) = 0
  /-- `ξ(u) • v = 0`. -/
  mul_ξ_left : ∀ u v : A, mul (ξ u) v = 0
  /-- `D(u) • v = 0`. -/
  mul_D_left : ∀ u v : A, mul (D u) v = 0
  /-- `u • ξ(v) = (-1)^(|u||v|) v • ξ(u)`. -/
  mul_ξ_comm : ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j →
    mul u (ξ v) = koszulSign i j • mul v (ξ u)
  /-- `L^•_{b₀} = 0`. -/
  leftMul_b₀ : ∀ v : A, mul b₀ v = 0
  /-- `D(ξ(u)) = (-1)^(|u||d|) u • b₀`. -/
  D_comp_ξ : ∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → D (ξ u) = koszulSign i p_d • mul u b₀
  /-- `D(u • v) = (-1)^(|u||d|) u • D(v)`. -/
  D_mul : ∀ ⦃i : ZMod 2⦄ ⦃u : A⦄, u ∈ 𝒜 i → ∀ v : A, D (mul u v) = koszulSign i p_d • mul u (D v)
  /-- `λ = 0`. -/
  lam_eq_zero : lam = 0
  /-- `ξ(b₀) = 0`. -/
  ξ_b₀ : ξ b₀ = 0
  /-- When `d` is odd (`1 - (-1)^|d| = 2`), `D(b₀) = 0`. -/
  D_b₀_of_odd : p_d = 1 → D b₀ = 0
  /-- `ξ² = 0`. -/
  ξ_sq : ξ.comp ξ = 0
  /-- `ξ ∘ D = 0`. -/
  ξ_comp_D : ξ.comp D = 0
  /-- When `d` is odd (`1 - (-1)^|d| = 2`), `D² = 0`. -/
  D_sq_of_odd : p_d = 1 → D.comp D = 0

/-- Section 4.2 (`Eq. \eqref{produit-semi}`): `(K d ⊕ A, •̄)` is a left-Leibniz `L`-superalgebra
iff `(D, ξ, b₀, lam)` satisfies `IsAlmostSemiDirectContext`. -/
theorem almostSemiDirect_isLeftLeibniz_and_isL_iff [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p_d : ZMod 2} {mul : A →ₗ[K] A →ₗ[K] A} {D ξ : A →ₗ[K] A}
    {b₀ : A} {lam : K} (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (hD : TauCeti.LinearMap.IsHomogeneous D 𝒜 𝒜 p_d)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ 𝒜 𝒜 p_d) (hb₀ : b₀ ∈ 𝒜 0)
    (hlam : p_d = 1 → lam = 0) :
    (IsLeftLeibnizSuper (almostSemiDirectGrading 𝒜 p_d) (almostSemiDirectMul mul D ξ b₀ lam) ∧
      IsLSuper (almostSemiDirectGrading 𝒜 p_d) (almostSemiDirectMul mul D ξ b₀ lam)) ↔
      IsAlmostSemiDirectContext 𝒜 p_d mul D ξ b₀ lam := by
  have hhomA := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  have hLsA := ((isLSuper_iff 𝒜).mp hLs).2
  have h0A := mul_eq_zero_of_isLeftLeibniz_and_isL hL hLs
  have hhom : IsHomogeneousBilinearMap (almostSemiDirectGrading 𝒜 p_d) 0
      (almostSemiDirectMul mul D ξ b₀ lam) := by
    intro i j x y hx hy; rw [add_zero]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · simp only [almostSemiDirectMul_apply]
      rcases eq_zero_or_eq_one p_d with rfl | rfl
      · by_cases hi : i = 0
        · rw [hy.1 (by simpa [hi] using hne), mul_zero, zero_mul]
        · rw [hx.1 (Ne.symm hi), zero_mul, zero_mul]
      · rw [hlam rfl, mul_zero]
    · simp only [almostSemiDirectMul_apply]
      have h1 : (x.1 * y.1) • b₀ ∈ 𝒜 (i + j) := by
        by_cases hxi : p_d = i
        · by_cases hyj : p_d = j
          · have hij : i + j = 0 := by
              rw [← hxi, ← hyj]; rcases eq_zero_or_eq_one p_d with rfl | rfl <;> decide
            rw [hij]; exact Submodule.smul_mem _ _ hb₀
          · rw [hy.1 hyj, mul_zero, zero_smul]; exact zero_mem _
        · rw [hx.1 hxi, zero_mul, zero_smul]; exact zero_mem _
      have h2 : x.1 • D y.2 ∈ 𝒜 (i + j) := by
        by_cases hxi : p_d = i
        · rw [← hxi, add_comm]; exact Submodule.smul_mem _ _ (hD.map_mem hy.2)
        · rw [hx.1 hxi, zero_smul]; exact zero_mem _
      have h3 : y.1 • ξ x.2 ∈ 𝒜 (i + j) := by
        by_cases hyj : p_d = j
        · rw [← hyj]; exact Submodule.smul_mem _ _ (hξ.map_mem hx.2)
        · rw [hy.1 hyj, zero_smul]; exact zero_mem _
      exact add_mem (add_mem (add_mem h1 h2) h3) (by simpa using hhomA hx.2 hy.2)
  have hd_mem : ((1 : K), (0 : A)) ∈ almostSemiDirectGrading 𝒜 p_d p_d :=
    ⟨fun h ↦ absurd rfl h, zero_mem _⟩
  constructor
  · rintro ⟨hL', hLs'⟩
    let _ := decompositionAlmostSemiDirectGrading 𝒜 p_d
    have h0 := mul_eq_zero_of_isLeftLeibniz_and_isL hL' hLs'
    have hLs'' := ((isLSuper_iff _).mp hLs').2
    have hlam0 : lam = 0 := by
      have h := congrArg Prod.fst (h0 (1, 0) (1, 0) (1, 0))
      simp only [almostSemiDirectMul_apply, one_mul, mul_one, map_zero, smul_zero, add_zero,
        Prod.fst_zero] at h
      exact mul_self_eq_zero.mp (by simpa [mul_assoc] using h)
    refine
      { ξ_mul := fun u v ↦ by simpa using congrArg Prod.snd (h0 (0, u) (0, v) (1, 0))
        mul_ξ_left := fun u v ↦ by simpa using congrArg Prod.snd (h0 (0, u) (1, 0) (0, v))
        mul_D_left := fun u v ↦ by simpa using congrArg Prod.snd (h0 (1, 0) (0, u) (0, v))
        mul_ξ_comm := fun i j u v hu hv ↦ by
          simpa using congrArg Prod.snd (hLs'' i j (0, u) (0, v)
            ⟨fun _ ↦ rfl, hu⟩ ⟨fun _ ↦ rfl, hv⟩ (1, 0))
        leftMul_b₀ := fun v ↦ by simpa [hlam0] using congrArg Prod.snd (h0 (1, 0) (1, 0) (0, v))
        D_comp_ξ := fun i u hu ↦ by
          simpa [hlam0, koszulSign_comm] using congrArg Prod.snd
            (hLs'' p_d i (1, 0) (0, u) hd_mem ⟨fun _ ↦ rfl, hu⟩ (1, 0))
        D_mul := fun i u hu v ↦ by
          simpa [koszulSign_comm] using congrArg Prod.snd
            (hLs'' p_d i (1, 0) (0, u) hd_mem ⟨fun _ ↦ rfl, hu⟩ (0, v))
        lam_eq_zero := hlam0
        ξ_b₀ := by simpa [hlam0] using congrArg Prod.snd (h0 (1, 0) (1, 0) (1, 0))
        D_b₀_of_odd := fun hp ↦ eq_zero_of_eq_neg_mod (K := K) <| by
          simpa [hlam0, hp] using congrArg Prod.snd
            (hLs'' p_d p_d (1, 0) (1, 0) hd_mem hd_mem (1, 0))
        ξ_sq := LinearMap.ext fun u ↦ by simpa using congrArg Prod.snd (h0 (0, u) (1, 0) (1, 0))
        ξ_comp_D := LinearMap.ext fun u ↦ by
          simpa using congrArg Prod.snd (h0 (1, 0) (0, u) (1, 0))
        D_sq_of_odd := fun hp ↦ LinearMap.ext fun u ↦ eq_zero_of_eq_neg_mod (K := K) <| by
          simpa [hp] using congrArg Prod.snd (hLs'' p_d p_d (1, 0) (1, 0) hd_mem hd_mem (0, u)) }
  · intro hc
    have hlam0 := hc.lam_eq_zero
    have hξ2 : ∀ u, ξ (ξ u) = 0 := fun u ↦ LinearMap.congr_fun hc.ξ_sq u
    have hξD : ∀ u, ξ (D u) = 0 := fun u ↦ LinearMap.congr_fun hc.ξ_comp_D u
    have h0bar : ∀ x y z : K × A,
        almostSemiDirectMul mul D ξ b₀ lam (almostSemiDirectMul mul D ξ b₀ lam x y) z = 0 :=
      fun x y z ↦ Prod.ext (by simp [hlam0]) (by
        simp [hlam0, hc.ξ_b₀, hξD, hξ2, hc.ξ_mul, hc.leftMul_b₀, hc.mul_D_left, hc.mul_ξ_left, h0A])
    have hLs' : IsLSuper (almostSemiDirectGrading 𝒜 p_d) (almostSemiDirectMul mul D ξ b₀ lam) := by
      refine (isLSuper_iff _).mpr ⟨hhom, fun i j x y hx hy z ↦ Prod.ext (by simp [hlam0]) ?_⟩
      simp only [almostSemiDirectMul_apply, hlam0, mul_zero, zero_smul, zero_add,
        map_add, map_smul, Prod.smul_snd, smul_add, add_zero]
      have hDD : x.1 • y.1 • D (D z.2) = koszulSign i j • (y.1 • x.1 • D (D z.2)) := by
        by_cases hxi : p_d = i
        · by_cases hyj : p_d = j
          · rw [← hxi, ← hyj]; rcases eq_zero_or_eq_one p_d with rfl | rfl
            · rw [koszulSign_zero_left, one_smul, smul_comm]
            · simp [show D (D z.2) = 0 from LinearMap.congr_fun (hc.D_sq_of_odd rfl) z.2]
          · simp [hy.1 hyj]
        · simp [hx.1 hxi]
      have hDb0 : x.1 • (y.1 * z.1) • D b₀ = koszulSign i j • (y.1 • (x.1 * z.1) • D b₀) := by
        by_cases hxi : p_d = i
        · by_cases hyj : p_d = j
          · rw [← hxi, ← hyj]; rcases eq_zero_or_eq_one p_d with rfl | rfl
            · simp only [koszulSign_zero_left, one_smul, smul_smul]; ring_nf
            · simp [hc.D_b₀_of_odd rfl]
          · simp [hy.1 hyj]
        · simp [hx.1 hxi]
      have hDξ1 : x.1 • z.1 • D (ξ y.2) = koszulSign i j • ((x.1 * z.1) • mul y.2 b₀) := by
        by_cases hxi : p_d = i
        · rw [← hxi, hc.D_comp_ξ hy.2, koszulSign_comm p_d j, smul_smul]
          rcases Int.units_eq_one_or (koszulSign j p_d) with h | h <;> simp [h]
        · simp [hx.1 hxi]
      have hDξ2 : (y.1 * z.1) • mul x.2 b₀ = koszulSign i j • (y.1 • z.1 • D (ξ x.2)) := by
        by_cases hyj : p_d = j
        · rw [← hyj, hc.D_comp_ξ hx.2, smul_smul]
          rcases Int.units_eq_one_or (koszulSign i p_d) with h | h <;> simp [h]
        · simp [hy.1 hyj]
      have hDmul1 : x.1 • D (mul y.2 z.2) = koszulSign i j • (x.1 • mul y.2 (D z.2)) := by
        by_cases hxi : p_d = i
        · rw [← hxi, hc.D_mul hy.2 z.2, koszulSign_comm p_d j]
          rcases Int.units_eq_one_or (koszulSign j p_d) with h | h <;> simp [h]
        · simp [hx.1 hxi]
      have hDmul2 : y.1 • mul x.2 (D z.2) = koszulSign i j • (y.1 • D (mul x.2 z.2)) := by
        by_cases hyj : p_d = j
        · rw [← hyj, hc.D_mul hx.2 z.2]
          rcases Int.units_eq_one_or (koszulSign i p_d) with h | h <;> simp [h]
        · simp [hy.1 hyj]
      have hmulξ : z.1 • mul x.2 (ξ y.2) = koszulSign i j • (z.1 • mul y.2 (ξ x.2)) := by
        rw [hc.mul_ξ_comm hx.2 hy.2]
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]
      rw [hDb0, hDD, hDξ1, hDmul1, hDξ2, hDmul2, hmulξ, hLsA i j x.2 y.2 hx.2 hy.2 z.2]; abel
    exact ⟨(isLeftLeibnizSuper_iff _).mpr ⟨hhom, fun i j x y hx hy z ↦ by
      rw [h0bar, ((isLSuper_iff _).mp hLs').2 i j x y hx hy z, sub_self]⟩, hLs'⟩

end CentralAndSemiDirect

/-! ### Unified double-extension carrier `K × B × K`, grading, form, and central cocycle -/

section DoubleExtElems

variable {K B : Type*} [Field K] [AddCommGroup B]

/-- The extension generator `d = (1, 0, 0) ∈ K × B × K`. -/
def doubleExtD : K × B × K := (1, 0, 0)
theorem doubleExtD_def : (doubleExtD : K × B × K) = (1, 0, 0) := by rfl
@[simp] theorem doubleExtD_fst : (doubleExtD : K × B × K).1 = 1 := by rfl
@[simp] theorem doubleExtD_snd_fst : (doubleExtD : K × B × K).2.1 = 0 := by rfl
@[simp] theorem doubleExtD_snd_snd : (doubleExtD : K × B × K).2.2 = 0 := by rfl

/-- The central generator `e = (0, 0, 1) ∈ K × B × K`. -/
def doubleExtE : K × B × K := (0, 0, 1)
theorem doubleExtE_def : (doubleExtE : K × B × K) = (0, 0, 1) := by rfl
@[simp] theorem doubleExtE_fst : (doubleExtE : K × B × K).1 = 0 := by rfl
@[simp] theorem doubleExtE_snd_fst : (doubleExtE : K × B × K).2.1 = 0 := by rfl
@[simp] theorem doubleExtE_snd_snd : (doubleExtE : K × B × K).2.2 = 1 := by rfl

end DoubleExtElems

section DoubleExtCarrier

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B]

/-- Superspace grading on `K × B × K` (`K d ⊕ B ⊕ K e`) with `|d| = p_d` and `|e| = p_e`. -/
def doubleExtGrading (ℬ : ZMod 2 → Submodule K B) (p_d p_e : ZMod 2) :
    ZMod 2 → Submodule K (K × B × K) :=
  almostSemiDirectGrading (centralExtGrading ℬ p_e) p_d

theorem doubleExtGrading_def (ℬ : ZMod 2 → Submodule K B) (p_d p_e : ZMod 2) :
    doubleExtGrading ℬ p_d p_e = almostSemiDirectGrading (centralExtGrading ℬ p_e) p_d := by rfl

@[simp] theorem mem_doubleExtGrading_iff {ℬ : ZMod 2 → Submodule K B} {p_d p_e i : ZMod 2}
    {x : K × B × K} :
    x ∈ doubleExtGrading ℬ p_d p_e i ↔
      (p_d ≠ i → x.1 = 0) ∧ x.2.1 ∈ ℬ i ∧ (p_e ≠ i → x.2.2 = 0) := Iff.rfl

/-- Computable internal `ZMod 2`-decomposition on `K × B × K` along `doubleExtGrading ℬ p_d p_e`. -/
@[instance_reducible]
def decompositionDoubleExtGrading (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (p_d p_e : ZMod 2) : DirectSum.Decomposition (doubleExtGrading ℬ p_d p_e) :=
  let _ := decompositionCentralExtGrading ℬ p_e
  decompositionAlmostSemiDirectGrading (centralExtGrading ℬ p_e) p_d

/-- Canonical inclusion `B →ₗ[K] K × B × K` sending `u ↦ (0, u, 0)`. -/
def doubleExtInlB : B →ₗ[K] K × B × K := (0 : B →ₗ[K] K).prod (LinearMap.inl K B K)
theorem doubleExtInlB_def :
    (doubleExtInlB : B →ₗ[K] K × B × K) = (0 : B →ₗ[K] K).prod (LinearMap.inl K B K) := by rfl
@[simp] theorem doubleExtInlB_apply (u : B) : (doubleExtInlB u : K × B × K) = (0, u, 0) := by rfl

/-- Canonical projection `K × B × K →ₗ[K] B` sending `(α, u, γ) ↦ u`. -/
def doubleExtProjB : K × B × K →ₗ[K] B := (LinearMap.fst K B K).comp (LinearMap.snd K K (B × K))
theorem doubleExtProjB_def :
    (doubleExtProjB : K × B × K →ₗ[K] B) =
      (LinearMap.fst K B K).comp (LinearMap.snd K K (B × K)) := by rfl
@[simp] theorem doubleExtProjB_apply (x : K × B × K) : doubleExtProjB x = x.2.1 := by rfl

/-- The extension generator `d` belongs to `doubleExtGrading ℬ p_d p_e p_d`. -/
theorem doubleExtD_mem (ℬ : ZMod 2 → Submodule K B) (p_d p_e : ZMod 2) :
    (doubleExtD : K × B × K) ∈ doubleExtGrading ℬ p_d p_e p_d :=
  ⟨fun h ↦ absurd rfl h, zero_mem _, fun _ ↦ rfl⟩

/-- The central generator `e` belongs to `doubleExtGrading ℬ p_d p_e p_e`. -/
theorem doubleExtE_mem (ℬ : ZMod 2 → Submodule K B) (p_d p_e : ZMod 2) :
    (doubleExtE : K × B × K) ∈ doubleExtGrading ℬ p_d p_e p_e :=
  ⟨fun _ ↦ rfl, zero_mem _, fun h ↦ absurd rfl h⟩

/-- Inclusion of a homogeneous element of `B` preserves parity in `doubleExtGrading`. -/
theorem doubleExtInlB_mem {ℬ : ZMod 2 → Submodule K B} {p_d p_e i : ZMod 2} {u : B}
    (hu : u ∈ ℬ i) : (doubleExtInlB u : K × B × K) ∈ doubleExtGrading ℬ p_d p_e i :=
  ⟨fun _ ↦ rfl, hu, fun _ ↦ rfl⟩

/-- Decomposition of any element of `K × B × K` along `K d ⊕ B ⊕ K e`. -/
theorem doubleExt_eq_add_d_inlB_e (x : K × B × K) :
    x = x.1 • doubleExtD + doubleExtInlB x.2.1 + x.2.2 • doubleExtE := by ext <;> simp

/-- Unified double-extension bilinear form on `K × B × K` with `|d| = p_d` and `|e| = p_e`:
`⟨(α₁, u₁, γ₁), (α₂, u₂, γ₂)⟩ = ⟨u₁, u₂⟩_B + (-1)^(p_d p_e) α₁ γ₂ + γ₁ α₂`. -/
def doubleExtForm (form : LinearMap.BilinForm K B) (p_d p_e : ZMod 2) :
    LinearMap.BilinForm K (K × B × K) :=
  LinearMap.mk₂ K
    (fun x y ↦ form x.2.1 y.2.1 + koszulSign p_d p_e • (x.1 * y.2.2) + x.2.2 * y.1)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, add_mul, smul_add]; ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rcases Int.units_eq_one_or (koszulSign p_d p_e) with h | h <;> simp [h] <;> ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add]; ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      rcases Int.units_eq_one_or (koszulSign p_d p_e) with h | h <;> simp [h] <;> ring)

@[simp] theorem doubleExtForm_apply (form : LinearMap.BilinForm K B) (p_d p_e : ZMod 2)
    (x y : K × B × K) :
    doubleExtForm form p_d p_e x y =
      form x.2.1 y.2.1 + koszulSign p_d p_e • (x.1 * y.2.2) + x.2.2 * y.1 := by rfl

/-- The double-extension form on `K × B × K` is pseudo-Euclidean of parity `p_d + p_e`. -/
theorem isPseudoEuclideanSuperspace_doubleExtForm {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {p_d p_e : ZMod 2}
    (hPE : IsPseudoEuclideanSuperspace ℬ (p_d + p_e) form) :
    IsPseudoEuclideanSuperspace (doubleExtGrading ℬ p_d p_e) (p_d + p_e)
      (doubleExtForm form p_d p_e) := by
  have ⟨hH, hSymm, hNd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  rw [isPseudoEuclideanSuperspace_iff, isHomogeneousForm_iff, isSuperSymmForm_iff]
  refine ⟨fun i j x y hx hy hij ↦ ?_, fun i j x y hx hy ↦ ?_, ?_, ?_⟩
  · have h1 : x.1 * y.2.2 = 0 := by
      by_cases hxi : p_d = i
      · by_cases hye : p_e = j
        · exact absurd (by rw [← hxi, ← hye]) hij
        · rw [hy.2.2 hye, mul_zero]
      · rw [hx.1 hxi, zero_mul]
    have h2 : x.2.2 * y.1 = 0 := by
      by_cases hxe : p_e = i
      · by_cases hyd : p_d = j
        · exact absurd (by rw [← hxe, ← hyd, add_comm]) hij
        · rw [hy.1 hyd, mul_zero]
      · rw [hx.2.2 hxe, zero_mul]
    simp [(isHomogeneousForm_iff.mp hH) i j _ _ hx.2.1 hy.2.1 hij, h1, h2]
  · simp only [doubleExtForm_apply, (isSuperSymmForm_iff.mp hSymm) i j _ _ hx.2.1 hy.2.1, smul_add]
    have h1 : koszulSign p_d p_e • (y.1 * x.2.2) = koszulSign i j • (x.2.2 * y.1) := by
      by_cases hyd : p_d = j
      · by_cases hxe : p_e = i
        · rw [← hyd, ← hxe, koszulSign_comm, mul_comm]
        · simp [hx.2.2 hxe]
      · simp [hy.1 hyd]
    have h2 : y.2.2 * x.1 = koszulSign i j • (koszulSign p_d p_e • (x.1 * y.2.2)) := by
      by_cases hxd : p_d = i
      · by_cases hye : p_e = j
        · rw [← hxd, ← hye, smul_smul, koszulSign_mul_self, one_smul, mul_comm]
        · simp [hy.2.2 hye]
      · simp [hx.1 hxd]
    rw [h1, h2]; abel
  · intro x hx
    have hx1 : x.1 = 0 := by
      have h := hx doubleExtE
      simp only [doubleExtForm_apply, doubleExtE_fst, doubleExtE_snd_fst, doubleExtE_snd_snd,
        map_zero, mul_one, mul_zero, zero_add, add_zero] at h
      rcases Int.units_eq_one_or (koszulSign p_d p_e) with hs | hs <;> simp_all
    exact Prod.ext hx1 (Prod.ext (hNd.1 x.2.1 fun u ↦ by simpa using hx (doubleExtInlB u))
      (by simpa using hx doubleExtD))
  · intro x hx
    have hx3 : x.2.2 = 0 := by
      have h := hx doubleExtD
      simp only [doubleExtForm_apply, doubleExtD_fst, doubleExtD_snd_fst, doubleExtD_snd_snd,
        map_zero, LinearMap.zero_apply, one_mul, zero_mul, zero_add, add_zero] at h
      rcases Int.units_eq_one_or (koszulSign p_d p_e) with hs | hs <;> simp_all
    exact Prod.ext (by simpa using hx doubleExtE)
      (Prod.ext (hNd.2 x.2.1 fun u ↦ by simpa using hx (doubleExtInlB u)) hx3)

/-- Helper connecting `∀ u, form (ξ u) x = 0` with `x ∈ ker ξ*` for any super-adjoint `ξ*`. -/
theorem form_apply_eq_zero_iff_superAdjoint_eq_zero {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p d : ZMod 2} {form : LinearMap.BilinForm K B}
    (hPE : IsPseudoEuclideanSuperspace ℬ p form) {ξ ξStar : B →ₗ[K] B}
    (hadj : IsSuperAdjoint ℬ form d ξ ξStar) (x : B) :
    (∀ u : B, form (ξ u) x = 0) ↔ ξStar x = 0 := by
  have hadj' := (isSuperAdjoint_iff.mp hadj).2.2
  constructor
  · intro h; refine (isPseudoEuclideanSuperspace_iff.mp hPE).2.2.2 _ fun u ↦ ?_
    rw [← proj_zero_add_proj_one ℬ u, map_add, LinearMap.add_apply]
    have hc : ∀ i : ZMod 2, form (proj ℬ i u) (ξStar x) = 0 := fun i ↦ by
      have heq := hadj' i _ (proj_mem ℬ i u) x; rw [h] at heq
      rcases Int.units_eq_one_or (koszulSign d i) with hs | hs <;> simp_all
    rw [hc 0, hc 1, add_zero]
  · intro h u
    rw [← proj_zero_add_proj_one ℬ u, map_add, map_add, LinearMap.add_apply]
    have hc : ∀ i : ZMod 2, form (ξ (proj ℬ i u)) x = 0 := fun i ↦ by
      rw [hadj' i _ (proj_mem ℬ i u) x, h, map_zero, smul_zero]
    rw [hc 0, hc 1, add_zero]

/-- Helper connecting `∀ u v, form (ξ u) (ξ v) = 0` with `ξ* ∘ ξ = 0` for any super-adjoint `ξ*`. -/
theorem form_comp_eq_zero_iff_superAdjoint_comp {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p d : ZMod 2} {form : LinearMap.BilinForm K B}
    (hPE : IsPseudoEuclideanSuperspace ℬ p form) {ξ ξStar : B →ₗ[K] B}
    (hadj : IsSuperAdjoint ℬ form d ξ ξStar) :
    (∀ u v : B, form (ξ u) (ξ v) = 0) ↔ ξStar.comp ξ = 0 := by
  rw [LinearMap.ext_iff]
  exact ⟨fun h v ↦ (form_apply_eq_zero_iff_superAdjoint_eq_zero hPE hadj (ξ v)).mp (fun u ↦ h u v),
    fun h u v ↦ (form_apply_eq_zero_iff_superAdjoint_eq_zero hPE hadj (ξ v)).mpr (h v) u⟩

/-- Unified central-extension cocycle `μ(u, v) = -⟨ξ u, τ_{p_d}(v)⟩_B`: gives `-⟨ξ u, v⟩_B` for
`p_d = 0` (Lemma 1) and `-(-1)^|v| ⟨ξ u, v⟩_B` for `p_d = 1` (Lemmas 3 and 5). -/
def doubleExtCentralForm (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ] (p_d : ZMod 2)
    (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) : LinearMap.BilinForm K B :=
  -(form.comp ξ (parityTwist ℬ p_d))

theorem doubleExtCentralForm_def (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (p_d : ZMod 2) (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) :
    doubleExtCentralForm ℬ p_d form ξ = -(form.comp ξ (parityTwist ℬ p_d)) := by rfl

@[simp] theorem doubleExtCentralForm_apply (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (p_d : ZMod 2) (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) (u v : B) :
    doubleExtCentralForm ℬ p_d form ξ u v = -form (ξ u) (parityTwist ℬ p_d v) := by
  rw [doubleExtCentralForm_def, LinearMap.BilinForm.neg_apply, LinearMap.BilinForm.comp_apply]

/-- Evaluation of `doubleExtCentralForm` on a homogeneous second argument `v ∈ ℬ j`. -/
theorem doubleExtCentralForm_apply_of_mem (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (p_d : ZMod 2) (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) {j : ZMod 2} {v : B}
    (hv : v ∈ ℬ j) (u : B) :
    doubleExtCentralForm ℬ p_d form ξ u v = -(koszulSign j p_d • form (ξ u) v) := by
  rw [doubleExtCentralForm_apply, parityTwist_apply_of_mem ℬ p_d hv, map_units_smul']

private lemma parityTwist_involutive (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (p_d : ZMod 2) (w : B) : parityTwist ℬ p_d (parityTwist ℬ p_d w) = w := by
  rcases eq_zero_or_eq_one p_d with rfl | rfl
  · rw [parityTwist_zero, LinearMap.id_apply, LinearMap.id_apply]
  · rw [parityTwist_one, parityInvolution_involutive]

/-- Unified characterization covering Lemmas `\ref{Lemma1}`, `\ref{Lemma3}`, and `\ref{Lemma5}`
for all base parities `p` and extension parities `p_d`. -/
theorem doubleExtCentral_isLeftLeibniz_and_isL_iff [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p p_d : ZMod 2} {form : LinearMap.BilinForm K B}
    {mul : B →ₗ[K] B →ₗ[K] B} {ξ : B →ₗ[K] B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ p_d) :
    (IsLeftLeibnizSuper (centralExtGrading ℬ (p + p_d))
        (centralExtMul mul (doubleExtCentralForm ℬ p_d form ξ)) ∧
      IsLSuper (centralExtGrading ℬ (p + p_d))
        (centralExtMul mul (doubleExtCentralForm ℬ p_d form ξ))) ↔
      ((∀ u v : B, ξ (mul u v) = 0) ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : B⦄, u ∈ ℬ i → v ∈ ℬ j →
          mul u (ξ v) = koszulSign i j • mul v (ξ u)) := by
  have ⟨hL, hLs⟩ := doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN
  have ⟨hPE, _, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN
  have ⟨hH, _, hNd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hSkew' := (isLeftMulSkew_iff ℬ).mp hSkew
  have hhomB := ((isLeftLeibnizSuper_iff ℬ).mp hL).1
  have hμ : IsHomogeneousForm ℬ (p + p_d) (doubleExtCentralForm ℬ p_d form ξ) :=
    isHomogeneousForm_iff.mpr fun i j u v hu hv hij ↦ by
      rw [doubleExtCentralForm_apply_of_mem ℬ p_d form ξ hv u]
      have hne : (i + p_d) + j ≠ p := fun h ↦ hij <| by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one p with rfl | rfl <;>
          rcases eq_zero_or_eq_one p_d with rfl | rfl <;> first | rfl | exact absurd h (by decide)
      rw [(isHomogeneousForm_iff.mp hH) (i + p_d) j _ _ (hξ.map_mem hu) hv hne, smul_zero, neg_zero]
  rw [centralExt_isLeftLeibniz_and_isL_iff hL hLs hμ, isCentralExtCocycle_iff]
  have hstep : ∀ {i j k : ZMod 2} {u v w : B}, u ∈ ℬ i → v ∈ ℬ j → w ∈ ℬ k →
      doubleExtCentralForm ℬ p_d form ξ u (mul v w) =
        koszulSign k p_d • koszulSign i j • form (mul v (ξ u)) w := by
    intro i j k u v w hu hv hw
    rw [doubleExtCentralForm_apply_of_mem ℬ p_d form ξ (by simpa using hhomB hv hw) u]
    have hsk := congrArg (fun a ↦ -(koszulSign j (i + p_d) • a)) (hSkew' j (i + p_d) _ _ hv
      (hξ.map_mem hu) w)
    simp only [smul_neg, neg_neg, smul_smul, koszulSign_mul_self, one_smul] at hsk
    rw [← hsk, smul_neg, neg_neg, smul_smul, smul_smul]
    have hs : koszulSign (j + k) p_d * koszulSign j (i + p_d) =
        koszulSign k p_d * koszulSign i j := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;>
        rcases eq_zero_or_eq_one p_d with rfl | rfl <;> decide
    rw [hs]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u v ↦ hNd.1 _ fun w ↦ ?_,
      fun i j u v hu hv ↦ sub_eq_zero.mp <| hNd.1 _ fun w ↦ ?_⟩
    · have hw := h1 u v (parityTwist ℬ p_d w)
      rw [doubleExtCentralForm_apply, parityTwist_involutive, neg_eq_zero] at hw
      exact hw
    · rw [← proj_zero_add_proj_one ℬ w, map_add]
      have hc : ∀ k : ZMod 2,
          form (mul u (ξ v) - koszulSign i j • mul v (ξ u)) (proj ℬ k w) = 0 := fun k ↦ by
        have hw := h2 i j u v hu hv (proj ℬ k w)
        rw [hstep hu hv (proj_mem ℬ k w), hstep hv hu (proj_mem ℬ k w), koszulSign_comm j i,
          smul_comm (koszulSign i j) (koszulSign k p_d), smul_smul (koszulSign i j),
          koszulSign_mul_self, one_smul] at hw
        have hcancel := congrArg (koszulSign k p_d • ·) hw
        simp only [smul_smul, ← mul_assoc, koszulSign_mul_self, one_mul, one_smul] at hcancel
        rw [map_sub, LinearMap.sub_apply, map_units_smul', LinearMap.smul_apply, ← hcancel,
          sub_self]
      rw [hc 0, hc 1, add_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨fun u v w ↦ by simp [h1 u v], fun i j u v hu hv w ↦ ?_⟩
    rw [← proj_zero_add_proj_one ℬ w, map_add, map_add, map_add, map_add, smul_add]
    have hc : ∀ k : ZMod 2,
        doubleExtCentralForm ℬ p_d form ξ u (mul v (proj ℬ k w)) =
          koszulSign i j • doubleExtCentralForm ℬ p_d form ξ v (mul u (proj ℬ k w)) := fun k ↦ by
      rw [hstep hu hv (proj_mem ℬ k w), hstep hv hu (proj_mem ℬ k w), h2 hu hv,
        map_units_smul', LinearMap.smul_apply, koszulSign_comm j i]
      simp only [smul_smul]
      have hs : koszulSign k p_d * koszulSign i j =
          koszulSign i j * (koszulSign k p_d * (koszulSign i j * koszulSign i j)) := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;>
          rcases eq_zero_or_eq_one p_d with rfl | rfl <;> decide
      rw [hs]
    rw [hc 0, hc 1]

/-- Helper: nilpotency of any double extension on `K × B × K` implies nilpotency of `(B, mul)`. -/
theorem isNilpotentSuper_of_doubleExt_nilpotent {mul : B →ₗ[K] B →ₗ[K] B}
    {extMul : (K × B × K) →ₗ[K] (K × B × K) →ₗ[K] (K × B × K)}
    (h1 : ∀ x y : K × B × K, (extMul x y).1 = 0)
    (hB : ∀ u v : B, ∀ r s : K, (extMul (0, u, r) (0, v, s)).2.1 = mul u v)
    (hNil : IsNilpotentSuper extMul) : IsNilpotentSuper mul := by
  have hlift : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ nilpotentSeries mul n,
      ∃ r : K, ((0 : K), z, r) ∈ nilpotentSeries extMul n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn z hz; match n with
      | 0 => exact absurd hn (by omega)
      | 1 => rw [nilpotentSeries_one]; exact ⟨0, trivial⟩
      | m + 2 =>
        rw [nilpotentSeries_add_two] at hz
        let S : Submodule K B :=
          { carrier := {w | ∃ r : K, ((0 : K), w, r) ∈ nilpotentSeries extMul (m + 2)}
            zero_mem' := ⟨0, zero_mem _⟩
            add_mem' := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by simpa using add_mem hr₁ hr₂⟩
            smul_mem' := fun c _ ⟨r, hr⟩ ↦
              ⟨c * r, by simpa [smul_eq_mul] using Submodule.smul_mem _ c hr⟩ }
        have hle : ⨆ i : Fin (m + 1),
            mulSubmodule mul (nilpotentSeries mul (i.1 + 1))
              (nilpotentSeries mul (m + 1 - i.1)) ≤ S :=
          iSup_le fun i ↦ mulSubmodule_le_iff.mpr fun u hu v hv ↦ by
            obtain ⟨r, hr⟩ := ih (i.1 + 1) (by omega) (by omega) u hu
            obtain ⟨s, hs⟩ := ih (m + 1 - i.1) (by omega) (by omega) v hv
            refine ⟨(extMul (0, u, r) (0, v, s)).2.2, ?_⟩
            have hmem : extMul (0, u, r) (0, v, s) ∈ nilpotentSeries extMul (m + 2) := by
              rw [nilpotentSeries_add_two]
              exact Submodule.mem_iSup_of_mem i (mul_mem_mulSubmodule hr hs)
            have heq : ((0 : K), mul u v, (extMul (0, u, r) (0, v, s)).2.2) =
                extMul (0, u, r) (0, v, s) :=
              Prod.ext (h1 _ _).symm (Prod.ext (hB u v r s).symm rfl)
            rwa [heq]
        exact hle hz
  rcases isNilpotentSuper_iff.mp hNil with ⟨n, hn, hbot⟩
  refine isNilpotentSuper_iff.mpr ⟨n, hn, (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
  obtain ⟨r, hr⟩ := hlift n hn z hz
  rw [hbot, Submodule.mem_bot] at hr
  exact congrArg (fun x : K × B × K ↦ x.2.1) hr

end DoubleExtCarrier

end Papers.arxiv_2605_20775
