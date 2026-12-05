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

public import Papers.arxiv_2605_20775.NovikovStructure
import Mathlib.LinearAlgebra.Dimension.Free
import PaperLib.LinearAlgebra.BilinearForm.Adjoint

/-!
# Section 3.1 (Part 2): Nilpotency, Orthogonal Ideals, and Milnor Superalgebras

Formalization of the second half of Section 3.1 of Saïd Benayadi, Sofiane Bouarroudj, and Hamza El
Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`):

- Proposition `\ref{Nil}`: `(A, •)` is nilpotent iff `A⁻` is nilpotent iff every `L_u^•` is
  nilpotent.
- `Eq. \eqref{ortogonal}`: `(A • A)⊥ = N_r(A, •)` and `[A, A]⊥ = {u | (R_u^•)* = R_u^•}`.
- Proposition `\ref{gg abelian}`: abelianness and ideal properties of `A • A`, `[A, A]`, and
  `[A, A]⊥`, and equality `[A, A] = A • A` when either is non-degenerate.
- Definition `\ref{defmilnor}` and Proposition `\ref{milnor}`: Milnor superalgebras and their
  structure and inclusion in pseudo-Euclidean Novikov superalgebras.
- Theorem `\ref{ ideal non degenere}` and Corollary `\ref{nilpotent}`: non-degenerate `A • A`
  implies Milnor structure, and `A⁻` is nilpotent iff `• = 0`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 3.1 (lines 966–1220).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic and linear-algebra helpers -/

private lemma map_units_smul''' {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply''' {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_eq_zero_iff''' {M : Type*} [AddCommGroup M] (u : ℤˣ) {x : M} :
    u • x = 0 ↔ x = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma eq_zero_of_eq_neg'' {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) :
    a = 0 := by
  have h2 : (2 : K) * a = 0 := by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma biadd_eq_zero_of_hom' {K A M : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup M] (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] (f : A → A → M)
    (hl : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hr : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (h : ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → f u v = 0) (u v : A) : f u v = 0 := by
  rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v, hl, hr, hr,
    h 0 0 _ _ (proj_mem 𝒜 0 u) (proj_mem 𝒜 0 v), h 0 1 _ _ (proj_mem 𝒜 0 u) (proj_mem 𝒜 1 v),
    h 1 0 _ _ (proj_mem 𝒜 1 u) (proj_mem 𝒜 0 v), h 1 1 _ _ (proj_mem 𝒜 1 u) (proj_mem 𝒜 1 v),
    add_zero, add_zero]

private lemma exists_add_eq_of_isCompl {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {S T : Submodule K A} (h : IsCompl S T) (x : A) :
    ∃ a ∈ S, ∃ b ∈ T, a + b = x :=
  Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top)

private noncomputable def gradedBasis' {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] :
    Module.Basis (Fin (Module.finrank K ↥(𝒜 0)) ⊕ Fin (Module.finrank K ↥(𝒜 1))) K A :=
  ((Module.finBasis K ↥(𝒜 0)).prod (Module.finBasis K ↥(𝒜 1))).map
    (Submodule.prodEquivOfIsCompl (𝒜 0) (𝒜 1) (Superalgebra.isCompl 𝒜))

private lemma gradedBasis'_mem {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (α : Fin (Module.finrank K ↥(𝒜 0)) ⊕ Fin (Module.finrank K ↥(𝒜 1))) :
    gradedBasis' 𝒜 α ∈ 𝒜 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) α) := by
  cases α with
  | inl i =>
    simp only [gradedBasis', Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, add_zero]
    exact (Module.finBasis K ↥(𝒜 0) i).2
  | inr j =>
    simp only [gradedBasis', Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, zero_add]
    exact (Module.finBasis K ↥(𝒜 1) j).2

private lemma finrank_add_orthogonal {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S) :
    Module.finrank K S + Module.finrank K (B.orthogonal S) = Module.finrank K A := by
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hφ : LinearMap.ker (S.dualRestrict.comp B) = B.orthogonal S := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.ext_iff,
      Submodule.dualRestrict_apply, LinearMap.zero_apply,
      mem_orthogonal_iff_right_of_isGraded hH hS hgr]
    exact ⟨fun h y hy ↦ h ⟨y, hy⟩, fun h y ↦ h y.1 y.2⟩
  have hsurj : Function.Surjective (S.dualRestrict.comp B) := fun f ↦ by
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    obtain ⟨v, hv⟩ := (LinearMap.BilinForm.isPerfPair_iff_nondegenerate.mpr hnd).bijective_left.2
      (f.comp (S.projectionOnto T hST))
    refine ⟨v, LinearMap.ext fun x ↦ ?_⟩
    simp [LinearMap.comp_apply, Submodule.dualRestrict_apply, hv,
      Submodule.projectionOnto_apply_left]
  have hrk := LinearMap.finrank_range_add_finrank_ker (S.dualRestrict.comp B)
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hφ] at hrk

private lemma derivedSubmodule_le_prodSubmodule {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} (hLA : IsLieAdmissibleSuper 𝒜 mul) :
    let _ := hLA.toLieSuperalgebra
    LieSuperalgebra.derivedSubmodule 𝒜 ≤ prodSubmodule mul := by
  intro _
  rw [LieSuperalgebra.derivedSubmodule_le_iff]
  intro u v
  change unnormSuperComm 𝒜 mul u v ∈ prodSubmodule mul
  rw [unnormSuperComm_apply]
  exact sub_mem (mul_mem_prodSubmodule mul u v)
    (add_mem (mul_mem_prodSubmodule mul v (proj 𝒜 0 u))
      (mul_mem_prodSubmodule mul (proj 𝒜 0 v - proj 𝒜 1 v) (proj 𝒜 1 u)))

private lemma isAbelianSubalgebra_of_mul_eq_zero {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} (hLA : IsLieAdmissibleSuper 𝒜 mul) {S : Submodule K A}
    (hgr : IsGradedSubmodule 𝒜 S) (h0 : ∀ x ∈ S, ∀ y ∈ S, mul x y = 0) :
    let _ := hLA.toLieSuperalgebra
    LieSuperalgebra.IsAbelianSubalgebra 𝒜 S := by
  intro _ x hx y hy
  change unnormSuperComm 𝒜 mul x y = 0
  rw [unnormSuperComm_apply, h0 x hx y hy, h0 y hy _ (hgr 0 x hx),
    h0 _ (sub_mem (hgr 0 y hy) (hgr 1 y hy)) _ (hgr 1 x hx), add_zero, sub_self]

/-! ### Proposition `\ref{Nil}` (Nilpotency equivalence without super-Engel) -/

section Nilpotency

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]

private lemma nilpotentSeries_succ_eq_leftLowerSeries {mul : A →ₗ[K] A →ₗ[K] A}
    (hz : ∀ u v w : A, mul (mul u v) w = 0) :
    ∀ n : ℕ, nilpotentSeries mul (n + 1) = leftLowerSeries mul n
  | 0 => by rw [nilpotentSeries_one, leftLowerSeries_zero]
  | n + 1 => by
    have hle : ∀ m : ℕ, 2 ≤ m → nilpotentSeries mul m ≤ prodSubmodule mul := fun m hm ↦ by
      rcases m with _ | _ | k
      · omega
      · omega
      · rw [nilpotentSeries_add_two]
        exact iSup_le fun _ ↦ mulSubmodule_le_iff.mpr fun x _ y _ ↦ mul_mem_prodSubmodule mul x y
    have hbot : ∀ {S T : Submodule K A}, S ≤ prodSubmodule mul → mulSubmodule mul S T = ⊥ :=
      fun hS ↦ le_bot_iff.mp <| mulSubmodule_le_iff.mpr fun x hx y _ ↦ by
        rw [Submodule.mem_bot]
        change x ∈ LinearMap.ker (mul.flip y)
        exact (prodSubmodule_le_iff.mpr fun u v ↦ hz u v y) (hS hx)
    rw [nilpotentSeries_add_two, leftLowerSeries_succ,
      ← nilpotentSeries_succ_eq_leftLowerSeries hz n]
    refine le_antisymm (iSup_le fun i ↦ ?_) (le_iSup_of_le ⟨0, Nat.zero_lt_succ n⟩ (by simp))
    rcases Nat.eq_zero_or_pos i.1 with hi | hi
    · simp only [hi, zero_add, Nat.sub_zero, nilpotentSeries_one]; exact le_rfl
    · rw [hbot (hle (i.1 + 1) (by omega))]; exact bot_le

private lemma lieLowerCentralSeries_le_nilpotentSeries {mul : A →ₗ[K] A →ₗ[K] A}
    (hLA : IsLieAdmissibleSuper 𝒜 mul) :
    let _ := hLA.toLieSuperalgebra
    ∀ n : ℕ, lieLowerCentralSeries 𝒜 n ≤ nilpotentSeries mul (n + 1) := by
  intro _
  have hgr : ∀ m : ℕ, 1 ≤ m → IsGradedSubmodule 𝒜 (nilpotentSeries mul m) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases m with _ | _ | k
      · omega
      · rw [nilpotentSeries_one]; exact fun _ _ _ ↦ trivial
      · rw [nilpotentSeries_add_two]
        intro d x hx
        have hle : (⨆ i : Fin (k + 1), mulSubmodule mul (nilpotentSeries mul (i.1 + 1))
            (nilpotentSeries mul (k + 1 - i.1))) ≤
            (⨆ i : Fin (k + 1), mulSubmodule mul (nilpotentSeries mul (i.1 + 1))
              (nilpotentSeries mul (k + 1 - i.1))).comap (proj 𝒜 d) :=
          iSup_le fun i z hz ↦ Submodule.mem_iSup_of_mem i
            (isGradedSubmodule_mulSubmodule 𝒜 hLA.1 (ih (i.1 + 1) (by omega) (by omega))
              (ih (k + 1 - i.1) (by omega) (by omega)) d z hz)
        exact hle hx
  intro n
  induction n with
  | zero => rw [lieLowerCentralSeries_zero, nilpotentSeries_one]
  | succ n ih =>
    rw [lieLowerCentralSeries_succ, nilpotentSeries_add_two, mulSubmodule_le_iff]
    intro x _ y hy
    have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → b ∈ nilpotentSeries mul (n + 1) →
        unnormSuperComm 𝒜 mul a b ∈
          ⨆ r : Fin (n + 1), mulSubmodule mul (nilpotentSeries mul (r.1 + 1))
            (nilpotentSeries mul (n + 1 - r.1)) := fun {i j a b} ha hb hbN ↦ by
      rw [unnormSuperComm_apply_of_mem 𝒜 mul ha hb]
      have h1 : mul a b ∈
          ⨆ r : Fin (n + 1), mulSubmodule mul (nilpotentSeries mul (r.1 + 1))
            (nilpotentSeries mul (n + 1 - r.1)) :=
        Submodule.mem_iSup_of_mem (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
          (by simpa only [zero_add, Nat.sub_zero, nilpotentSeries_one] using
            mul_mem_mulSubmodule (mul := mul) (S := ⊤) trivial hbN)
      have h2 : mul b a ∈
          ⨆ r : Fin (n + 1), mulSubmodule mul (nilpotentSeries mul (r.1 + 1))
            (nilpotentSeries mul (n + 1 - r.1)) :=
        Submodule.mem_iSup_of_mem (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))
          (by simpa only [Nat.add_sub_cancel_left, nilpotentSeries_one] using
            mul_mem_mulSubmodule (mul := mul) (T := ⊤) hbN trivial)
      rcases Int.units_eq_one_or (koszulSign i j) with h | h
      · rw [h, one_smul]; exact sub_mem h1 h2
      · rw [h, Units.neg_smul, one_smul, sub_neg_eq_add]; exact add_mem h1 h2
    change unnormSuperComm 𝒜 mul x y ∈ _
    rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 y]
    simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
      exact hhom (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (hgr (n + 1) (by omega) _ y (ih hy))

private lemma ad_listProd_eq_leftMul_sub_rightMul [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    let _ :=
      ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
    ∀ (xs : List A) (u : A),
      ((xs ++ [u]).map (LieSuperalgebra.bracket 𝒜)).prod =
        (xs.map (leftMul mul)).prod * leftMul mul u -
          (xs.map (leftMul mul)).prod * rightMul 𝒜 mul u := by
  intro _
  have ⟨_, _, _, hRR, hRL⟩ := hPEN.eq_kly0
  have had : ∀ x : A, LieSuperalgebra.bracket 𝒜 x = leftMul mul x - rightMul 𝒜 mul x := fun x ↦
    LinearMap.ext fun y ↦ unnormSuperComm_eq_leftMul_sub_rightMul 𝒜 mul x y
  intro xs
  induction xs with
  | nil => intro u; simp [had]
  | cons a t ih =>
    intro u
    rw [List.cons_append, List.map_cons, List.prod_cons, ih u, List.map_cons, List.prod_cons,
      had a, sub_mul]
    have hRzero : rightMul 𝒜 mul a * ((t.map (leftMul mul)).prod * leftMul mul u -
        (t.map (leftMul mul)).prod * rightMul 𝒜 mul u) = 0 := by
      cases t with
      | nil =>
        simp only [List.map_nil, List.prod_nil, one_mul, mul_sub]
        change (rightMul 𝒜 mul a).comp (leftMul mul u) -
          (rightMul 𝒜 mul a).comp (rightMul 𝒜 mul u) = 0
        rw [hRL, hRR, sub_self]
      | cons b s =>
        simp only [List.map_cons, List.prod_cons, mul_sub, ← mul_assoc]
        rw [show rightMul 𝒜 mul a * leftMul mul b = 0 from hRL a b]
        simp only [zero_mul, sub_self]
    rw [hRzero, sub_zero, mul_sub, mul_assoc, mul_assoc]

private lemma listProd_leftMul_eq_zero_of_leftLowerSeries {mul : A →ₗ[K] A →ₗ[K] A} :
    ∀ (k : ℕ) (f : A →ₗ[K] A),
      (∀ xs : List A, xs.length = k → f * (xs.map (leftMul mul)).prod = 0) →
      ∀ y ∈ leftLowerSeries mul k, f y = 0
  | 0, f, hf, _, _ => by rw [show f = 0 by simpa using hf [] rfl]; rfl
  | k + 1, f, hf, y, hy => by
    rw [leftLowerSeries_succ] at hy
    change y ∈ LinearMap.ker f
    refine (mulSubmodule_le_iff.mpr fun u _ z hz ↦ ?_) hy
    rw [LinearMap.mem_ker, ← leftMul_apply, ← mul_apply_eq_comp]
    exact listProd_leftMul_eq_zero_of_leftLowerSeries k (f * leftMul mul u)
      (fun xs hlen ↦ by
        simpa [List.map_cons, List.prod_cons, mul_assoc] using hf (u :: xs) (by simp [hlen])) z hz

private lemma listProd_bracket_mem_lieLowerCentralSeries (ℒ : ZMod 2 → Submodule K A)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] :
    ∀ (xs : List A) (w : A), (xs.map (LieSuperalgebra.bracket ℒ)).prod w ∈
      lieLowerCentralSeries ℒ xs.length
  | [], _ => by rw [List.length_nil, lieLowerCentralSeries_zero]; trivial
  | a :: t, w => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, lieLowerCentralSeries_succ,
      mul_apply_eq_comp]
    exact mul_mem_mulSubmodule (S := ⊤) trivial (listProd_bracket_mem_lieLowerCentralSeries ℒ t w)

/-- Proposition `\ref{Nil}` (part 1): a pseudo-Euclidean Novikov superalgebra `(A, •, B)` is
nilpotent iff its associated Lie superalgebra `A⁻` is nilpotent. -/
theorem isNilpotentSuper_iff_isNilpotentLieSuper [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    let _ :=
      ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
    IsNilpotentSuper mul ↔ IsNilpotentLieSuper 𝒜 := by
  intro _
  have hLA := ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper
  have ⟨hz, _, _, hRR, _⟩ := hPEN.eq_kly0
  rw [isNilpotentSuper_iff, isNilpotentLieSuper_iff]
  constructor
  · rintro ⟨n, hn, hAn⟩
    refine ⟨n - 1, le_bot_iff.mp ?_⟩
    have hle := lieLowerCentralSeries_le_nilpotentSeries hLA (n - 1)
    rwa [Nat.sub_add_cancel hn, hAn] at hle
  · rintro ⟨n₀, hn₀⟩
    rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀_pos
    · exact ⟨1, le_rfl, by rwa [nilpotentSeries_one, ← lieLowerCentralSeries_zero 𝒜]⟩
    · refine ⟨n₀ + 2, by omega, ?_⟩
      rw [nilpotentSeries_succ_eq_leftLowerSeries hz (n₀ + 1), ← le_bot_iff]
      intro y hy
      rw [Submodule.mem_bot]
      refine listProd_leftMul_eq_zero_of_leftLowerSeries (n₀ + 1) 1 (fun xs hlen ↦ ?_) y hy
      rw [one_mul]
      obtain ⟨ys, u, rfl⟩ : ∃ (ys : List A) (u : A), xs = ys ++ [u] := by
        rcases List.eq_nil_or_concat xs with rfl | ⟨ys, u, rfl⟩
        · simp at hlen
        · exact ⟨ys, u, List.concat_eq_append⟩
      have hylen : ys.length = n₀ := by simp at hlen; omega
      obtain ⟨zs, v, rfl⟩ : ∃ (zs : List A) (v : A), ys = zs ++ [v] := by
        rcases List.eq_nil_or_concat ys with rfl | ⟨zs, v, rfl⟩
        · simp at hylen; omega
        · exact ⟨zs, v, List.concat_eq_append⟩
      have had_n₀ : ((zs ++ [v]).map (LieSuperalgebra.bracket 𝒜)).prod = 0 :=
        LinearMap.ext fun w ↦ by
          have hm := listProd_bracket_mem_lieLowerCentralSeries 𝒜 (zs ++ [v]) w
          rwa [hylen, hn₀, Submodule.mem_bot] at hm
      have had_n₁ : (((zs ++ [v]) ++ [u]).map (LieSuperalgebra.bracket 𝒜)).prod = 0 := by
        rw [List.map_append, List.prod_append, had_n₀, zero_mul]
      have hLR_eq : ((zs ++ [v]).map (leftMul mul)).prod * rightMul 𝒜 mul u = 0 := by
        have heq := ad_listProd_eq_leftMul_sub_rightMul hPEN zs v
        rw [had_n₀] at heq
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          sub_eq_zero.mp heq.symm, mul_assoc,
          show rightMul 𝒜 mul v * rightMul 𝒜 mul u = 0 from hRR v u, mul_zero]
      have h2 := ad_listProd_eq_leftMul_sub_rightMul hPEN (zs ++ [v]) u
      rw [had_n₁, hLR_eq, sub_zero] at h2
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      exact h2.symm

private lemma list_prod_extract_pow {ι E : Type*} [DecidableEq ι] [Ring E] (f : ι → E)
    (hcomm : ∀ a b : ι, ∃ ε : ℤˣ, f a * f b = ε • (f b * f a)) :
    ∀ (l : List ι) (a : ι),
      ∃ ε : ℤˣ, (l.map f).prod =
        ε • (f a ^ (l.filter (fun b ↦ decide (b = a))).length *
          ((l.filter (fun b ↦ decide (b ≠ a))).map f).prod)
  | [], a => ⟨1, by simp⟩
  | b :: t, a => by
    obtain ⟨ε, hε⟩ := list_prod_extract_pow f hcomm t a
    by_cases hba : b = a
    · subst hba
      refine ⟨ε, ?_⟩
      simp only [List.map_cons, List.prod_cons, List.filter_cons, decide_true, ↓reduceIte,
        List.length_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, hε, pow_succ']
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [mul_assoc]
    · have hpow : ∀ m : ℕ, ∃ δ : ℤˣ, f b * f a ^ m = δ • (f a ^ m * f b) := fun m ↦ by
        induction m with
        | zero => exact ⟨1, by simp⟩
        | succ m ihm =>
          obtain ⟨δ₁, hδ₁⟩ := hcomm b a
          obtain ⟨δ₂, hδ₂⟩ := ihm
          refine ⟨δ₁ * δ₂, ?_⟩
          rw [pow_succ', ← mul_assoc, hδ₁]
          rcases Int.units_eq_one_or δ₁ with rfl | rfl <;>
            rcases Int.units_eq_one_or δ₂ with rfl | rfl <;>
            simp [mul_assoc, hδ₂]
      obtain ⟨δ, hδ⟩ := hpow (t.filter (fun c ↦ decide (c = a))).length
      refine ⟨ε * δ, ?_⟩
      simp only [List.map_cons, List.prod_cons, List.filter_cons, hba, decide_false,
        Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, hε]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or δ with rfl | rfl <;>
        simp only [mul_one, neg_neg, one_smul, Units.neg_smul, mul_neg, ← mul_assoc] at hδ ⊢ <;>
        simp only [hδ, neg_mul, neg_neg, mul_assoc]

private lemma sum_filter_length_eq_length {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ l : List ι, ∑ a : ι, (l.filter (fun b ↦ decide (b = a))).length = l.length
  | [] => by simp
  | b :: t => by
    simp only [List.filter_cons, List.length_cons]
    have hsplit : ∀ a : ι,
        (if decide (b = a) = true then b :: t.filter (fun c ↦ decide (c = a))
          else t.filter (fun c ↦ decide (c = a))).length =
        (t.filter (fun c ↦ decide (c = a))).length + if b = a then 1 else 0 := fun a ↦ by
      by_cases h : b = a <;> simp [h]
    simp only [hsplit, Finset.sum_add_distrib, sum_filter_length_eq_length t]
    have h1 : ∑ a : ι, (if b = a then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single b (fun a _ hab ↦ by simp [Ne.symm hab]) (by simp)]; simp
    rw [h1]

/-- Proposition `\ref{Nil}` (part 2): a finite-dimensional pseudo-Euclidean Novikov superalgebra
`(A, •, B)` is nilpotent iff every left multiplication operator `L_u^•` is nilpotent. -/
theorem isNilpotentSuper_iff_forall_isNilpotent_leftMul [FiniteDimensional K A] [CharZero K]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    IsNilpotentSuper mul ↔ ∀ u : A, IsNilpotent (leftMul mul u) := by
  have ⟨hz, _, hLcomm, _, _⟩ := hPEN.eq_kly0
  rw [isNilpotentSuper_iff]
  constructor
  · rintro ⟨n, hn, hAn⟩ u
    refine ⟨n - 1, LinearMap.ext fun w ↦ ?_⟩
    have hmem : ∀ (k : ℕ) (x : A), ((leftMul mul u) ^ k) x ∈ leftLowerSeries mul k := fun k x ↦ by
      induction k with
      | zero => rw [leftLowerSeries_zero]; trivial
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, leftMul_apply, leftLowerSeries_succ]
        exact mul_mem_mulSubmodule (S := ⊤) trivial ih
    have hbot : leftLowerSeries mul (n - 1) = ⊥ := by
      rw [← nilpotentSeries_succ_eq_leftLowerSeries hz (n - 1), Nat.sub_add_cancel hn, hAn]
    exact (Submodule.mem_bot K).mp (hbot ▸ hmem (n - 1) w)
  · intro hnil
    let e := gradedBasis' 𝒜
    let ι := Fin (Module.finrank K ↥(𝒜 0)) ⊕ Fin (Module.finrank K ↥(𝒜 1))
    let par : ι → ZMod 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    have hcomm_e : ∀ α β : ι, ∃ ε : ℤˣ,
        leftMul mul (e α) * leftMul mul (e β) = ε • (leftMul mul (e β) * leftMul mul (e α)) := by
      intro α β
      refine ⟨koszulSign (par α) (par β), sub_eq_zero.mp ?_⟩
      simpa only [supercommutator_def] using
        hLcomm (par α) (par β) (e α) (e β) (gradedBasis'_mem 𝒜 α) (gradedBasis'_mem 𝒜 β)
    choose M hM using fun α : ι ↦ hnil (e α)
    let N : ℕ := (∑ α : ι, M α) + 1
    have hprod_idx : ∀ l : List ι, l.length = N → (l.map (fun α ↦ leftMul mul (e α))).prod = 0 := by
      intro l hlen
      have hgt : ∃ α : ι, M α < (l.filter (fun b ↦ decide (b = α))).length := by
        by_contra! hle
        have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦ hle α
        rw [sum_filter_length_eq_length l, hlen] at hsum
        omega
      obtain ⟨α, hα⟩ := hgt
      obtain ⟨ε, hε⟩ := list_prod_extract_pow (fun β ↦ leftMul mul (e β)) hcomm_e l α
      have hpow0 : leftMul mul (e α) ^ (l.filter (fun b ↦ decide (b = α))).length = 0 := by
        rw [← Nat.add_sub_of_le (Nat.le_of_lt hα), pow_add, hM α, zero_mul]
      rw [hε, hpow0, zero_mul, smul_zero]
    have hprod_all : ∀ (k : ℕ) (f : A →ₗ[K] A),
        (∀ l : List ι, l.length = k → f * (l.map (fun α ↦ leftMul mul (e α))).prod = 0) →
        ∀ xs : List A, xs.length = k → f * (xs.map (leftMul mul)).prod = 0 := fun k ↦ by
      induction k with
      | zero =>
        intro f hf xs hxs
        cases xs with
        | nil => simpa using hf [] rfl
        | cons _ _ => simp at hxs
      | succ k ih =>
        intro f hf xs hxs
        cases xs with
        | nil => simp at hxs
        | cons x t =>
          simp only [List.length_cons, Nat.succ.injEq] at hxs
          rw [List.map_cons, List.prod_cons, ← mul_assoc]
          have hx_mem : x ∈ Submodule.span K (Set.range e) := by rw [e.span_eq]; trivial
          refine Submodule.span_induction (p := fun y _ ↦
              (f * leftMul mul y) * (t.map (leftMul mul)).prod = 0) ?_ ?_ ?_ ?_ hx_mem
          · rintro _ ⟨α, rfl⟩
            exact ih (f * leftMul mul (e α)) (fun l hl ↦ by
              simpa [List.map_cons, List.prod_cons, mul_assoc] using hf (α :: l) (by simp [hl]))
              t hxs
          · rw [show leftMul mul (0 : A) = 0 from LinearMap.ext fun _ ↦ by simp [leftMul_apply],
              mul_zero, zero_mul]
          · intro y₁ y₂ _ _ h1 h2
            rw [show leftMul mul (y₁ + y₂) = leftMul mul y₁ + leftMul mul y₂ from
                LinearMap.ext fun _ ↦ by simp [leftMul_apply],
              mul_add, add_mul, h1, h2, add_zero]
          · intro r y _ hy
            rw [show leftMul mul (r • y) = r • leftMul mul y from
                LinearMap.ext fun _ ↦ by simp [leftMul_apply],
              mul_smul_comm, smul_mul_assoc, hy, smul_zero]
    refine ⟨N + 1, by omega, ?_⟩
    rw [nilpotentSeries_succ_eq_leftLowerSeries hz N, ← le_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    exact listProd_leftMul_eq_zero_of_leftLowerSeries N 1
      (hprod_all N 1 fun l hl ↦ by rw [one_mul]; exact hprod_idx l hl) y hy

end Nilpotency

/-! ### `Eq. \eqref{ortogonal}` and Proposition `\ref{gg abelian}` -/

section OrthogonalsAndDerivedIdeal

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]

/-- `Eq. \eqref{ortogonal}` (part 1): `(A • A)⊥ = N_r(A, •)` for every pseudo-Euclidean
superalgebra with `B`-antisymmetric left multiplications. -/
theorem orthogonal_prodSubmodule_eq_rightNormalizer {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) (hSkew : IsLeftMulSkew 𝒜 B mul) :
    B.orthogonal (prodSubmodule mul) = rightNormalizer 𝒜 mul := by
  obtain ⟨_, _, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hmul]
  constructor
  · intro hx u
    refine hnd.2 (mul u x) fun v ↦
      biadd_eq_zero_of_hom' 𝒜 (fun a b ↦ B b (mul a x))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun i j a b ha hb ↦ ?_) u v
    have h := hSk i j a b ha hb x
    rw [hx _ (mul_mem_prodSubmodule mul a b), eq_comm, neg_eq_zero,
      units_smul_eq_zero_iff'''] at h
    exact h
  · intro hx y hy
    change y ∈ LinearMap.ker (B.flip x)
    refine (prodSubmodule_le_iff.mpr fun u v ↦ ?_) hy
    change B (mul u v) x = 0
    exact biadd_eq_zero_of_hom' 𝒜 (fun a b ↦ B (mul a b) x)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun i j a b ha hb ↦ by rw [hSk i j a b ha hb x, hx, map_zero, smul_zero, neg_zero]) u v

/-- `Eq. \eqref{ortogonal}` (part 2): for a homogeneous element `u ∈ 𝒜 d` of a pseudo-Euclidean
Lie-admissible superalgebra with `B`-antisymmetric left multiplications, `u ∈ [A, A]⊥` iff `R_u^•`
is `B`-supersymmetric. -/
theorem mem_orthogonal_derivedSubmodule_iff_isSuperSymmEnd_rightMul {p d : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) (hLA : IsLieAdmissibleSuper 𝒜 mul)
    (hSkew : IsLeftMulSkew 𝒜 B mul) {u : A} (hu : u ∈ 𝒜 d) :
    let _ := hLA.toLieSuperalgebra
    u ∈ B.orthogonal (LieSuperalgebra.derivedSubmodule 𝒜) ↔
      IsSuperSymmEnd 𝒜 B d (rightMul 𝒜 mul u) := by
  intro _
  obtain ⟨_, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hS' := isSuperSymmForm_iff.mp hS
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  have hrel : ∀ {i j : ZMod 2} {v w : A}, v ∈ 𝒜 i → w ∈ 𝒜 j →
      B (LieSuperalgebra.bracket 𝒜 v w) u =
        -(koszulSign d (i + j) •
          (B (rightMul 𝒜 mul u v) w - koszulSign d i • B v (rightMul 𝒜 mul u w))) := by
    intro i j v w hv hw
    have hvu : mul v u ∈ 𝒜 (i + d) := by simpa only [add_zero] using hLA.1 hv hu
    change B (unnormSuperComm 𝒜 mul v w) u = _
    rw [unnormSuperComm_apply_of_mem 𝒜 mul hv hw, map_sub, LinearMap.sub_apply,
      map_units_smul''', units_smul_linearMap_apply''', hSk i j v w hv hw u,
      hSk j i w v hw hv u, hS' (i + d) j (mul v u) w hvu hw,
      rightMul_apply_of_mem 𝒜 mul hu hv, rightMul_apply_of_mem 𝒜 mul hu hw,
      map_units_smul''', units_smul_linearMap_apply''', map_units_smul''']
    simp only [smul_neg, sub_neg_eq_add, smul_sub, smul_smul]
    rw [show koszulSign i j * koszulSign (i + d) j = koszulSign d j by
        fin_cases i <;> fin_cases j <;> fin_cases d <;> decide,
      show koszulSign i j * koszulSign j i = 1 by fin_cases i <;> fin_cases j <;> decide,
      show koszulSign d (i + j) * koszulSign d i = koszulSign d j by
        fin_cases i <;> fin_cases j <;> fin_cases d <;> decide,
      show koszulSign d (i + j) * (koszulSign d i * koszulSign d j) = 1 by
        fin_cases i <;> fin_cases j <;> fin_cases d <;> decide, one_smul]
    abel
  rw [LinearMap.BilinForm.mem_orthogonal_iff, isSuperSymmEnd_iff]
  constructor
  · intro huO
    refine ⟨isHomogeneous_rightMul hLA.1 hu, fun i v hv w ↦ ?_⟩
    rw [← proj_zero_add_proj_one 𝒜 w, map_add, map_add, map_add, smul_add]
    have hcell : ∀ j : ZMod 2, B (rightMul 𝒜 mul u v) (proj 𝒜 j w) =
        koszulSign d i • B v (rightMul 𝒜 mul u (proj 𝒜 j w)) := fun j ↦ by
      have h0 := huO _ (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 v (proj 𝒜 j w))
      rwa [hrel hv (proj_mem 𝒜 j w), neg_eq_zero, units_smul_eq_zero_iff''', sub_eq_zero] at h0
    rw [hcell 0, hcell 1]
  · rintro ⟨_, hsym⟩ y hy
    change y ∈ LinearMap.ker (B.flip u)
    refine ((LieSuperalgebra.derivedSubmodule_le_iff (ℒ := 𝒜)).mpr fun v w ↦ ?_) hy
    change B (LieSuperalgebra.bracket 𝒜 v w) u = 0
    exact biadd_eq_zero_of_hom' 𝒜 (fun a b ↦ B (LieSuperalgebra.bracket 𝒜 a b) u)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun i j a b ha hb ↦ by rw [hrel ha hb, hsym i a ha b, sub_self, smul_zero, neg_zero]) v w

/-- `Eq. \eqref{ortogonal}` (part 2, finite-dimensional super-adjoint form):
for `u ∈ 𝒜 d`, `u ∈ [A, A]⊥ ↔ (R_u^•)* = R_u^•`. -/
theorem mem_orthogonal_derivedSubmodule_iff_superAdjoint_rightMul [FiniteDimensional K A]
    {p d : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) (hLA : IsLieAdmissibleSuper 𝒜 mul)
    (hSkew : IsLeftMulSkew 𝒜 B mul) {u : A} (hu : u ∈ 𝒜 d) :
    let _ := hLA.toLieSuperalgebra
    u ∈ B.orthogonal (LieSuperalgebra.derivedSubmodule 𝒜) ↔
      superAdjoint hPE d (rightMul 𝒜 mul u) = rightMul 𝒜 mul u :=
  (mem_orthogonal_derivedSubmodule_iff_isSuperSymmEnd_rightMul hPE hLA hSkew hu).trans
    (isSuperSymmEnd_iff_superAdjoint_eq hPE (isHomogeneous_rightMul hLA.1 hu))

/-- Proposition `\ref{gg abelian}` (parts (i) and (ii)): for a pseudo-Euclidean Novikov
superalgebra `(A, •, B)`:
(i) `•` is trivial on `A • A`, and `[A, A]` is an abelian ideal of `A⁻`;
(ii) `[A, A]` is a graded two-sided ideal of `(A, •)` and `[A, A]⊥` is a left ideal of `(A, •)`. -/
theorem IsPseudoEuclideanNovikovSuper.derived_and_prod_properties [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    let _ :=
      ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
    (∀ x ∈ prodSubmodule mul, ∀ y : A, mul x y = 0) ∧
      LieSuperalgebra.IsAbelianSubalgebra 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜) ∧
      IsGradedSubmodule 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜) ∧
      IsTwoSidedIdeal mul (LieSuperalgebra.derivedSubmodule 𝒜) ∧
      IsLeftIdeal mul (B.orthogonal (LieSuperalgebra.derivedSubmodule 𝒜)) := by
  intro _
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hLA := hNov.isLieAdmissibleSuper
  have ⟨hz, _, _, _, _⟩ := hPEN.eq_kly0
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  have hprod0 : ∀ x ∈ prodSubmodule mul, ∀ y : A, mul x y = 0 := fun x hx y ↦ by
    change x ∈ LinearMap.ker (mul.flip y)
    exact (prodSubmodule_le_iff.mpr fun u v ↦ hz u v y) hx
  have hder_le := derivedSubmodule_le_prodSubmodule hLA
  have hgr := LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜
  have hab := isAbelianSubalgebra_of_mul_eq_zero hLA hgr (fun x hx y _ ↦ hprod0 x (hder_le hx) y)
  have hideal : IsTwoSidedIdeal mul (LieSuperalgebra.derivedSubmodule 𝒜) :=
    isTwoSidedIdeal_iff.mpr
      ⟨fun u x hx ↦ by
        have heq : mul u x = LieSuperalgebra.bracket 𝒜 u x := by
          change mul u x = unnormSuperComm 𝒜 mul u x
          rw [unnormSuperComm_apply, hprod0 x (hder_le hx) (proj 𝒜 0 u),
            hprod0 _ (sub_mem (hder_le (hgr 0 x hx)) (hder_le (hgr 1 x hx))) (proj 𝒜 1 u),
            add_zero, sub_zero]
        rw [heq]; exact LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 u x,
       fun x hx u ↦ by rw [hprod0 x (hder_le hx) u]; exact zero_mem _⟩
  have hleft : IsLeftIdeal mul (B.orthogonal (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    isLeftIdeal_iff.mpr fun u w hw ↦ by
      have hgrO := isGradedSubmodule_orthogonal hH hS hgr
      rw [mem_orthogonal_iff_right_of_isGraded hH hS hgr]
      intro v hv
      rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 w]
      simp only [map_add, LinearMap.add_apply]
      have hcell : ∀ i j : ZMod 2, B (mul (proj 𝒜 i u) (proj 𝒜 j w)) v = 0 := fun i j ↦ by
        rw [hSk i j _ _ (proj_mem 𝒜 i u) (proj_mem 𝒜 j w) v,
          (mem_orthogonal_iff_right_of_isGraded hH hS hgr).mp (hgrO j w hw) _
            ((isTwoSidedIdeal_iff.mp hideal).1 _ v hv),
          smul_zero, neg_zero]
      simp only [hcell, add_zero]
  exact ⟨hprod0, hab, hgr, hideal, hleft⟩

/-- Proposition `\ref{gg abelian}` (part (iii)): on a finite-dimensional pseudo-Euclidean Novikov
superalgebra, if `[A, A]` or `A • A` is non-degenerate, then `[A, A] = A • A` and `[A, A]⊥` is an
abelian Lie subsuperalgebra of `A⁻`. -/
theorem IsPseudoEuclideanNovikovSuper.derivedSubmodule_eq_prodSubmodule_of_nondegenerate
    [FiniteDimensional K A] [CharZero K] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hnd :
      let _ :=
        ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
      (B.restrict (LieSuperalgebra.derivedSubmodule 𝒜)).Nondegenerate ∨
        (B.restrict (prodSubmodule mul)).Nondegenerate) :
    let _ :=
      ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
    LieSuperalgebra.derivedSubmodule 𝒜 = prodSubmodule mul ∧
      LieSuperalgebra.IsAbelianSubalgebra 𝒜
        (B.orthogonal (LieSuperalgebra.derivedSubmodule 𝒜)) := by
  intro _
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, hndB⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hLA := hNov.isLieAdmissibleSuper
  have ⟨hprod0, _, hgrD, _, _⟩ := hPEN.derived_and_prod_properties
  have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hLA.1
  have hgrDO := isGradedSubmodule_orthogonal hH hS hgrD
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  have hder_le := derivedSubmodule_le_prodSubmodule hLA
  have hR_prod0 : ∀ u : A, ∀ x ∈ prodSubmodule mul, rightMul 𝒜 mul u x = 0 := fun u x hx ↦ by
    rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 x]
    simp only [map_add, LinearMap.add_apply]
    have hc : ∀ i j : ZMod 2, rightMul 𝒜 mul (proj 𝒜 i u) (proj 𝒜 j x) = 0 := fun i j ↦ by
      rw [rightMul_apply_of_mem 𝒜 mul (proj_mem 𝒜 i u) (proj_mem 𝒜 j x),
        hprod0 _ (hgrP j x hx), smul_zero]
    simp only [hc, add_zero]
  have hOeq : B.orthogonal (LieSuperalgebra.derivedSubmodule 𝒜) =
      B.orthogonal (prodSubmodule mul) := by
    refine le_antisymm ?_ (fun x hx y hy ↦ hx y (hder_le hy))
    rw [orthogonal_prodSubmodule_eq_rightNormalizer hPE hLA.1 hSkew]
    have hhom_R0 : ∀ {d : ZMod 2} {u : A}, u ∈ 𝒜 d →
        u ∈ B.orthogonal (LieSuperalgebra.derivedSubmodule 𝒜) → rightMul 𝒜 mul u = 0 := by
      intro d u hu huO
      have hRu_sym :=
        (mem_orthogonal_derivedSubmodule_iff_isSuperSymmEnd_rightMul hPE hLA hSkew hu).mp huO
      have hR_perp : ∀ {S : Submodule K A}, S ≤ prodSubmodule mul →
          IsCompl S (B.orthogonal S) →
          (∀ v₂ ∈ B.orthogonal S, ∀ w₂ ∈ B.orthogonal S, B (rightMul 𝒜 mul u v₂) w₂ = 0) →
          rightMul 𝒜 mul u = 0 := fun hSP hcompl h2 ↦ LinearMap.ext fun v ↦ by
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := exists_add_eq_of_isCompl hcompl v
        rw [map_add, hR_prod0 u v₁ (hSP hv₁), zero_add]
        refine hndB.1 _ fun w ↦ ?_
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := exists_add_eq_of_isCompl hcompl w
        rw [map_add, h2 v₂ hv₂ w₂ hw₂, add_zero, ← proj_zero_add_proj_one 𝒜 v₂]
        simp only [map_add, LinearMap.add_apply]
        have hc : ∀ j : ZMod 2, B (rightMul 𝒜 mul u (proj 𝒜 j v₂)) w₁ = 0 := fun j ↦ by
          rw [(isSuperSymmEnd_iff.mp hRu_sym).2 j _ (proj_mem 𝒜 j v₂) w₁,
            hR_prod0 u w₁ (hSP hw₁), map_zero, smul_zero]
        rw [hc 0, hc 1, add_zero]
      rcases hnd with hndD | hndP
      · refine hR_perp hder_le (isCompl_orthogonal_of_nondegenerate_restrict hPE hgrD hndD)
          fun v₂ hv₂ w₂ hw₂ ↦ ?_
        rw [← proj_zero_add_proj_one 𝒜 v₂, ← proj_zero_add_proj_one 𝒜 w₂]
        simp only [map_add, LinearMap.add_apply]
        have hc : ∀ j k : ZMod 2, B (rightMul 𝒜 mul u (proj 𝒜 j v₂)) (proj 𝒜 k w₂) = 0 := by
          intro j k
          set a := proj 𝒜 j v₂; set c := proj 𝒜 k w₂
          have ha : a ∈ 𝒜 j := proj_mem 𝒜 j v₂; have hc' : c ∈ 𝒜 k := proj_mem 𝒜 k w₂
          have haO := hgrDO j v₂ hv₂; have hcO := hgrDO k w₂ hw₂
          rw [rightMul_apply_of_mem 𝒜 mul hu ha, map_units_smul''', units_smul_linearMap_apply''',
            units_smul_eq_zero_iff''']
          have hbr_ac : B (mul a u) c = koszulSign j d • B (mul u a) c := by
            have h0 := hcO _ (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 a u)
            change B (unnormSuperComm 𝒜 mul a u) c = 0 at h0
            rwa [unnormSuperComm_apply_of_mem 𝒜 mul ha hu, map_sub, LinearMap.sub_apply,
              map_units_smul''', units_smul_linearMap_apply''', sub_eq_zero] at h0
          have hbr_uc : B a (mul u c) = koszulSign d k • B a (mul c u) := by
            have h0 := (mem_orthogonal_iff_right_of_isGraded hH hS hgrD).mp haO _
              (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 u c)
            change B a (unnormSuperComm 𝒜 mul u c) = 0 at h0
            rwa [unnormSuperComm_apply_of_mem 𝒜 mul hu hc', map_sub, map_units_smul''',
              sub_eq_zero] at h0
          have h1 : B (mul a u) c = -(B a (mul u c)) := by
            rw [hbr_ac, hSk d j u a hu ha c, smul_neg, smul_smul, koszulSign_comm d j,
              koszulSign_mul_self, one_smul]
          have h2 : B a (mul u c) = B (mul a u) c := by
            rw [hbr_uc, ← map_units_smul''', ← rightMul_apply_of_mem 𝒜 mul hu hc']
            have hsym := congrArg (koszulSign d j • ·) ((isSuperSymmEnd_iff.mp hRu_sym).2 j a ha c)
            rw [smul_smul, koszulSign_mul_self, one_smul] at hsym
            rw [← hsym, rightMul_apply_of_mem 𝒜 mul hu ha, map_units_smul''',
              units_smul_linearMap_apply''', smul_smul, koszulSign_mul_self, one_smul]
          exact eq_zero_of_eq_neg'' (h1.trans (congrArg Neg.neg h2))
        simp only [hc, add_zero]
      · refine hR_perp le_rfl (isCompl_orthogonal_of_nondegenerate_restrict hPE hgrP hndP)
          fun v₂ _ w₂ hw₂ ↦ hw₂ _ (by
            rw [rightMul_def]
            exact add_mem (mul_mem_prodSubmodule mul _ _) (mul_mem_prodSubmodule mul _ _))
    intro u hu
    rw [← proj_zero_add_proj_one 𝒜 u]
    exact add_mem ((mem_rightNormalizer_iff 𝒜).mpr (hhom_R0 (proj_mem 𝒜 0 u) (hgrDO 0 u hu)))
      ((mem_rightNormalizer_iff 𝒜).mpr (hhom_R0 (proj_mem 𝒜 1 u) (hgrDO 1 u hu)))
  have hfinD := finrank_add_orthogonal hPE hgrD
  have hfinP := finrank_add_orthogonal hPE hgrP
  rw [hOeq] at hfinD
  refine ⟨Submodule.eq_of_le_of_finrank_eq hder_le (by omega),
    isAbelianSubalgebra_of_mul_eq_zero hLA hgrDO fun x _ y hy ↦ ?_⟩
  rw [hOeq, orthogonal_prodSubmodule_eq_rightNormalizer hPE hLA.1 hSkew,
    mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hLA.1] at hy
  exact hy x

end OrthogonalsAndDerivedIdeal

/-! ### Milnor superalgebras (Def `\ref{defmilnor}`–Cor `\ref{nilpotent}`) -/

section MilnorSuperalgebras

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]

/-- Definition `\ref{defmilnor}`: `(A, •, B)` is a Milnor superalgebra by means of a graded
ideal `I` if `(A, •, B)` is a pseudo-Euclidean Lie-admissible superalgebra with `B`-antisymmetric
left multiplications, and `I` is a non-degenerate graded two-sided ideal containing `A • A` such
that `L_u^• = 0` for all `u ∈ I`. -/
def IsMilnorSuperBy (p : ZMod 2) (B : LinearMap.BilinForm K A) (mul : A →ₗ[K] A →ₗ[K] A)
    (I : Submodule K A) : Prop :=
  IsPseudoEuclideanSuperspace 𝒜 p B ∧
    IsLeftMulSkew 𝒜 B mul ∧
    IsLieAdmissibleSuper 𝒜 mul ∧
    IsGradedSubmodule 𝒜 I ∧
    IsTwoSidedIdeal mul I ∧
    (B.restrict I).Nondegenerate ∧
    prodSubmodule mul ≤ I ∧
    ∀ u ∈ I, leftMul mul u = 0

theorem isMilnorSuperBy_def (p : ZMod 2) (B : LinearMap.BilinForm K A) (mul : A →ₗ[K] A →ₗ[K] A)
    (I : Submodule K A) :
    IsMilnorSuperBy 𝒜 p B mul I =
      (IsPseudoEuclideanSuperspace 𝒜 p B ∧ IsLeftMulSkew 𝒜 B mul ∧ IsLieAdmissibleSuper 𝒜 mul ∧
        IsGradedSubmodule 𝒜 I ∧ IsTwoSidedIdeal mul I ∧ (B.restrict I).Nondegenerate ∧
        prodSubmodule mul ≤ I ∧ ∀ u ∈ I, leftMul mul u = 0) := by rfl

@[simp] theorem isMilnorSuperBy_iff {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} {I : Submodule K A} :
    IsMilnorSuperBy 𝒜 p B mul I ↔
      IsPseudoEuclideanSuperspace 𝒜 p B ∧ IsLeftMulSkew 𝒜 B mul ∧ IsLieAdmissibleSuper 𝒜 mul ∧
        IsGradedSubmodule 𝒜 I ∧ IsTwoSidedIdeal mul I ∧ (B.restrict I).Nondegenerate ∧
        prodSubmodule mul ≤ I ∧ ∀ u ∈ I, leftMul mul u = 0 := Iff.rfl

/-- Definition `\ref{defmilnor}`: `(A, •, B)` is a Milnor superalgebra if it admits a graded
Milnor ideal `I`. -/
def IsMilnorSuper (p : ZMod 2) (B : LinearMap.BilinForm K A) (mul : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∃ I : Submodule K A, IsMilnorSuperBy 𝒜 p B mul I

theorem isMilnorSuper_def (p : ZMod 2) (B : LinearMap.BilinForm K A) (mul : A →ₗ[K] A →ₗ[K] A) :
    IsMilnorSuper 𝒜 p B mul = (∃ I : Submodule K A, IsMilnorSuperBy 𝒜 p B mul I) := by rfl

@[simp] theorem isMilnorSuper_iff {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} :
    IsMilnorSuper 𝒜 p B mul ↔ ∃ I : Submodule K A, IsMilnorSuperBy 𝒜 p B mul I := Iff.rfl

variable {𝒜}

/-- Proposition `\ref{milnor}`: structure of a finite-dimensional Milnor superalgebra by means of
a graded ideal `I`:
(i) `I` and `I⊥` have trivial multiplication and are abelian Lie subsuperalgebras of `A⁻`;
(ii) `A = I ⊕ I⊥`, `L_u^• = 0` for `u ∈ I`, and `L_u^• = ad_u` for `u ∈ I⊥`;
(iii) `Z(A⁻) = N(A, •) = {u ∈ A | L_u^• = 0 ∧ R_u^• = 0}`;
and in particular `(A, •, B)` is a pseudo-Euclidean Novikov superalgebra. -/
theorem IsMilnorSuperBy.structure [FiniteDimensional K A] [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A} {I : Submodule K A}
    (hM : IsMilnorSuperBy 𝒜 p B mul I) :
    let _ := ((isMilnorSuperBy_iff 𝒜).mp hM).2.2.1.toLieSuperalgebra
    ((∀ x ∈ I, ∀ y ∈ I, mul x y = 0) ∧
      (∀ x ∈ B.orthogonal I, ∀ y ∈ B.orthogonal I, mul x y = 0) ∧
      LieSuperalgebra.IsAbelianSubalgebra 𝒜 I ∧
      LieSuperalgebra.IsAbelianSubalgebra 𝒜 (B.orthogonal I)) ∧
    (IsCompl I (B.orthogonal I) ∧
      (∀ u ∈ I, leftMul mul u = 0) ∧
      (∀ u ∈ B.orthogonal I, leftMul mul u = LieSuperalgebra.bracket 𝒜 u)) ∧
    (LieSuperalgebra.centerSubmodule 𝒜 = twoSidedNormalizer 𝒜 mul) ∧
    IsPseudoEuclideanNovikovSuper 𝒜 p B mul := by
  intro _
  obtain ⟨hPE, hSkew, hLA, hgrI, _, hndI, hprod_le, hLI⟩ := (isMilnorSuperBy_iff 𝒜).mp hM
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hgrIO := isGradedSubmodule_orthogonal hH hS hgrI
  have hcompl := isCompl_orthogonal_of_nondegenerate_restrict hPE hgrI hndI
  have hIO_le_Nr : B.orthogonal I ≤ rightNormalizer 𝒜 mul := by
    rw [← orthogonal_prodSubmodule_eq_rightNormalizer hPE hLA.1 hSkew]
    exact fun x hx y hy ↦ hx y (hprod_le hy)
  have hRI0 : ∀ u ∈ B.orthogonal I, rightMul 𝒜 mul u = 0 := fun u hu ↦
    (mem_rightNormalizer_iff 𝒜).mp (hIO_le_Nr hu)
  have hI_triv : ∀ x ∈ I, ∀ y ∈ I, mul x y = 0 := fun x hx y _ ↦ by
    simpa only [leftMul_apply, LinearMap.zero_apply] using LinearMap.congr_fun (hLI x hx) y
  have hIO_triv : ∀ x ∈ B.orthogonal I, ∀ y ∈ B.orthogonal I, mul x y = 0 := fun x _ y hy ↦
    (mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hLA.1).mp (hIO_le_Nr hy) x
  have hI_ab := isAbelianSubalgebra_of_mul_eq_zero hLA hgrI hI_triv
  have hIO_ab := isAbelianSubalgebra_of_mul_eq_zero hLA hgrIO hIO_triv
  have hL_ad : ∀ u ∈ B.orthogonal I, leftMul mul u = LieSuperalgebra.bracket 𝒜 u := fun u hu ↦
    LinearMap.ext fun v ↦ by
      change leftMul mul u v = unnormSuperComm 𝒜 mul u v
      rw [unnormSuperComm_eq_leftMul_sub_rightMul 𝒜 mul, hRI0 u hu, LinearMap.zero_apply, sub_zero]
  have hZ : LieSuperalgebra.centerSubmodule 𝒜 = twoSidedNormalizer 𝒜 mul := by
    ext v
    rw [LieSuperalgebra.mem_centerSubmodule_iff, mem_twoSidedNormalizer_iff,
      mem_leftNormalizer_iff, mem_rightNormalizer_iff]
    constructor
    · intro hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := exists_add_eq_of_isCompl hcompl v
      have hv₁Z : ∀ x : A, LieSuperalgebra.bracket 𝒜 v₁ x = 0 := fun x ↦ by
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := exists_add_eq_of_isCompl hcompl x
        rw [map_add, hI_ab v₁ hv₁ x₁ hx₁, zero_add]
        have hsum : LieSuperalgebra.bracket 𝒜 v₁ x₂ + LieSuperalgebra.bracket 𝒜 v₂ x₂ = 0 := by
          rw [← LinearMap.add_apply, ← map_add, hv x₂]
        rwa [hIO_ab v₂ hv₂ x₂ hx₂, add_zero] at hsum
      have hv₂Z : ∀ x : A, LieSuperalgebra.bracket 𝒜 v₂ x = 0 := fun x ↦ by
        have hsum : LieSuperalgebra.bracket 𝒜 v₁ x + LieSuperalgebra.bracket 𝒜 v₂ x = 0 := by
          rw [← LinearMap.add_apply, ← map_add, hv x]
        rwa [hv₁Z x, zero_add] at hsum
      have hRv₁ : rightMul 𝒜 mul v₁ = 0 := LinearMap.ext fun x ↦ by
        have h0 := hv₁Z x
        change unnormSuperComm 𝒜 mul v₁ x = 0 at h0
        rwa [unnormSuperComm_eq_leftMul_sub_rightMul 𝒜 mul, hLI v₁ hv₁,
          LinearMap.zero_apply, zero_sub, neg_eq_zero] at h0
      refine ⟨fun x ↦ ?_, by rw [map_add, hRv₁, hRI0 v₂ hv₂, add_zero]⟩
      rw [map_add, LinearMap.add_apply,
        show mul v₁ x = 0 by
          simpa only [leftMul_apply, LinearMap.zero_apply] using LinearMap.congr_fun (hLI v₁ hv₁) x,
        zero_add]
      rw [← leftMul_apply, hL_ad v₂ hv₂, hv₂Z x]
    · rintro ⟨hL, hR⟩ x
      change unnormSuperComm 𝒜 mul v x = 0
      rw [unnormSuperComm_eq_leftMul_sub_rightMul 𝒜 mul, leftMul_apply, hL x, hR,
        LinearMap.zero_apply, sub_zero]
  have hNov : IsNovikovSuper 𝒜 mul := by
    have h14 := (tfae_isNovikovSuper_of_isLeftMulSkew hPE hLA.1 hSkew).out 1 4
    refine h14.mpr ⟨fun u v ↦ hLI (mul u v) (hprod_le (mul_mem_prodSubmodule mul u v)),
      fun i j u v hu hv ↦ ?_⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := exists_add_eq_of_isCompl hcompl u
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := exists_add_eq_of_isCompl hcompl v
    have hproj_eq : ∀ {k : ZMod 2} {a₁ a₂ : A}, a₁ ∈ I → a₂ ∈ B.orthogonal I →
        a₁ + a₂ ∈ 𝒜 k → a₂ ∈ 𝒜 k := fun {k a₁ a₂} ha₁ ha₂ hsum ↦ by
      have hp : proj 𝒜 k a₁ + proj 𝒜 k a₂ = a₁ + a₂ := by
        rw [← map_add, proj_of_mem_same 𝒜 hsum]
      have hdiff : proj 𝒜 k a₂ - a₂ = a₁ - proj 𝒜 k a₁ :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, hp, add_comm])
      have hmem_inf : proj 𝒜 k a₂ - a₂ ∈ I ⊓ B.orthogonal I :=
        ⟨hdiff ▸ sub_mem ha₁ (hgrI k a₁ ha₁), sub_mem (hgrIO k a₂ ha₂) ha₂⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem_inf
      exact (mem_iff_proj_eq_self 𝒜).mpr hmem_inf
    have hL_eq : ∀ {a₁ a₂ : A}, a₁ ∈ I → a₂ ∈ B.orthogonal I →
        leftMul mul (a₁ + a₂) = LieSuperalgebra.bracket 𝒜 a₂ :=
      fun {a₁ a₂} ha₁ ha₂ ↦ LinearMap.ext fun w ↦ by
        rw [leftMul_apply, map_add, LinearMap.add_apply,
          show mul a₁ w = 0 by
            simpa only [leftMul_apply, LinearMap.zero_apply] using
              LinearMap.congr_fun (hLI a₁ ha₁) w,
          zero_add, ← leftMul_apply, hL_ad a₂ ha₂]
    rw [hL_eq hu₁ hu₂, hL_eq hv₁ hv₂]
    refine LinearMap.ext fun w ↦ ?_
    rw [supercommutator_linearMap_apply, LinearMap.zero_apply,
      ← LieSuperalgebra.bracket_bracket_left 𝒜 w (hproj_eq hu₁ hu₂ hu) (hproj_eq hv₁ hv₂ hv),
      hIO_ab u₂ hu₂ v₂ hv₂, map_zero, LinearMap.zero_apply]
  exact ⟨⟨hI_triv, hIO_triv, hI_ab, hIO_ab⟩, ⟨hcompl, hLI, hL_ad⟩, hZ,
    (isPseudoEuclideanNovikovSuper_iff 𝒜).mpr ⟨hPE, hNov, hSkew⟩⟩

/-- Proposition `\ref{milnor}` ("In particular"): every finite-dimensional Milnor superalgebra is a
pseudo-Euclidean Novikov superalgebra. -/
theorem IsMilnorSuper.isPseudoEuclideanNovikovSuper [FiniteDimensional K A] [CharZero K]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hM : IsMilnorSuper 𝒜 p B mul) : IsPseudoEuclideanNovikovSuper 𝒜 p B mul := by
  obtain ⟨_, hMI⟩ := (isMilnorSuper_iff 𝒜).mp hM
  exact hMI.structure.2.2.2

/-- Theorem `\ref{ ideal non degenere}`: a finite-dimensional pseudo-Euclidean Novikov superalgebra
whose square `A • A` is non-degenerate is a Milnor superalgebra by means of `A • A = [A, A]`. -/
theorem IsPseudoEuclideanNovikovSuper.isMilnorSuperBy_prodSubmodule [FiniteDimensional K A]
    [CharZero K] {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) :
    let _ :=
      ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
    LieSuperalgebra.derivedSubmodule 𝒜 = prodSubmodule mul ∧
      IsMilnorSuperBy 𝒜 p B mul (prodSubmodule mul) := by
  intro _
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  have hLA := hNov.isLieAdmissibleSuper
  have hdeq := (hPEN.derivedSubmodule_eq_prodSubmodule_of_nondegenerate (Or.inr hnd)).1
  have ⟨hprod0, _, _, _, _⟩ := hPEN.derived_and_prod_properties
  refine ⟨hdeq, (isMilnorSuperBy_iff 𝒜).mpr ⟨hPE, hSkew, hLA,
    isGradedSubmodule_prodSubmodule 𝒜 hLA.1,
    isTwoSidedIdeal_iff.mpr
      ⟨fun u x _ ↦ mul_mem_prodSubmodule mul u x, fun x _ u ↦ mul_mem_prodSubmodule mul x u⟩,
    hnd, le_rfl, fun u hu ↦ LinearMap.ext fun v ↦ by
      rw [leftMul_apply, LinearMap.zero_apply]; exact hprod0 u hu v⟩⟩

/-- Corollary `\ref{nilpotent}`: on a finite-dimensional pseudo-Euclidean Novikov superalgebra with
non-degenerate square `A • A`, the associated Lie superalgebra `A⁻` is nilpotent iff the product
`•` is trivial (`mul = 0`). -/
theorem IsPseudoEuclideanNovikovSuper.isNilpotentLieSuper_iff_mul_eq_zero_of_nondegenerate
    [FiniteDimensional K A] [CharZero K] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) :
    let _ :=
      ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
    IsNilpotentLieSuper 𝒜 ↔ mul = 0 := by
  intro _
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hLA := hNov.isLieAdmissibleSuper
  constructor
  · intro hnil
    by_contra hmul_ne
    have ⟨hdeq, hM⟩ := hPEN.isMilnorSuperBy_prodSubmodule hnd
    have hDne : LieSuperalgebra.derivedSubmodule 𝒜 ≠ ⊥ := by
      rw [hdeq]
      intro hbot
      exact hmul_ne (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
        (Submodule.mem_bot K).mp (hbot ▸ mul_mem_prodSubmodule mul u v))
    have hC1 : lieLowerCentralSeries 𝒜 1 = LieSuperalgebra.derivedSubmodule 𝒜 := by
      rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_zero, mulSubmodule_def,
        LieSuperalgebra.derivedSubmodule_def]
      congr 1; ext z; simp
    have hanti : ∀ k : ℕ, lieLowerCentralSeries 𝒜 (k + 1) ≤ lieLowerCentralSeries 𝒜 k := fun k ↦ by
      induction k with
      | zero => rw [lieLowerCentralSeries_zero]; exact le_top
      | succ k ih =>
        rw [lieLowerCentralSeries_succ 𝒜 (k + 1), mulSubmodule_le_iff]
        intro _ _ y hy
        rw [lieLowerCentralSeries_succ 𝒜 k]
        exact mul_mem_mulSubmodule (S := ⊤) trivial (ih hy)
    classical
    have hex : ∃ n : ℕ, lieLowerCentralSeries 𝒜 n = ⊥ := isNilpotentLieSuper_iff.mp hnil
    let m := Nat.find hex
    have hm0 : lieLowerCentralSeries 𝒜 m = ⊥ := Nat.find_spec hex
    have hm2 : 2 ≤ m := by
      by_contra! hlt
      interval_cases m
      · rw [lieLowerCentralSeries_zero] at hm0
        exact hDne (le_bot_iff.mp (hm0 ▸ le_top))
      · exact hDne (hC1.symm.trans hm0)
    set k := m - 1
    have hk_ne : lieLowerCentralSeries 𝒜 k ≠ ⊥ := Nat.find_min hex (by omega)
    have hk_succ : lieLowerCentralSeries 𝒜 (k + 1) = ⊥ := by rwa [Nat.sub_add_cancel (by omega)]
    have hCk_le_D : lieLowerCentralSeries 𝒜 k ≤ LieSuperalgebra.derivedSubmodule 𝒜 := by
      rw [← hC1]
      have hmono : ∀ d : ℕ, lieLowerCentralSeries 𝒜 (1 + d) ≤ lieLowerCentralSeries 𝒜 1 :=
        fun d ↦ by
          induction d with
          | zero => exact le_rfl
          | succ d ih => exact (hanti (1 + d)).trans ih
      simpa only [Nat.add_sub_cancel' (show 1 ≤ k by omega)] using hmono (k - 1)
    have hCk_le_Z : lieLowerCentralSeries 𝒜 k ≤ LieSuperalgebra.centerSubmodule 𝒜 := by
      intro x hx
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      have h0 : ∀ w : A, LieSuperalgebra.bracket 𝒜 w x = 0 := fun w ↦ by
        have hmem : LieSuperalgebra.bracket 𝒜 w x ∈ lieLowerCentralSeries 𝒜 (k + 1) := by
          rw [lieLowerCentralSeries_succ]
          exact mul_mem_mulSubmodule (S := ⊤) (T := lieLowerCentralSeries 𝒜 k) trivial hx
        exact (Submodule.mem_bot K).mp (hk_succ ▸ hmem)
      intro y
      rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 y]
      simp only [map_add, LinearMap.add_apply]
      have hc : ∀ i j : ZMod 2,
          LieSuperalgebra.bracket 𝒜 (proj 𝒜 i x) (proj 𝒜 j y) = 0 := fun i j ↦ by
        rw [LieSuperalgebra.bracket_skew (proj_mem 𝒜 i x) (proj_mem 𝒜 j y), neg_eq_zero,
          units_smul_eq_zero_iff''']
        have hsum : LieSuperalgebra.bracket 𝒜 (proj 𝒜 j y) (proj 𝒜 0 x) +
            LieSuperalgebra.bracket 𝒜 (proj 𝒜 j y) (proj 𝒜 1 x) = 0 := by
          rw [← map_add, proj_zero_add_proj_one, h0]
        have hm0 := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) (proj_mem 𝒜 j y) (proj_mem 𝒜 0 x)
        have hm1 := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) (proj_mem 𝒜 j y) (proj_mem 𝒜 1 x)
        have hp := congrArg (proj 𝒜 (j + i)) hsum
        rw [map_add, map_zero] at hp
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rwa [proj_of_mem_same 𝒜 hm0, proj_of_mem_ne 𝒜 hm1 (by decide), add_zero] at hp
        · rwa [proj_of_mem_same 𝒜 hm0, proj_of_mem_ne 𝒜 hm1 (by decide), add_zero] at hp
        · rwa [proj_of_mem_ne 𝒜 hm0 (by decide), proj_of_mem_same 𝒜 hm1, zero_add] at hp
        · rwa [proj_of_mem_ne 𝒜 hm0 (by decide), proj_of_mem_same 𝒜 hm1, zero_add] at hp
      simp only [hc, add_zero]
    have hZ_le_O : LieSuperalgebra.centerSubmodule 𝒜 ≤ B.orthogonal (prodSubmodule mul) := by
      rw [hM.structure.2.2.1, orthogonal_prodSubmodule_eq_rightNormalizer hPE hLA.1 hSkew,
        twoSidedNormalizer_def]
      exact inf_le_right
    have hdisj := (restrict_nondegenerate_iff_disjoint_orthogonal hH hS
      (isGradedSubmodule_prodSubmodule 𝒜 hLA.1)).mp hnd
    have hle_bot : lieLowerCentralSeries 𝒜 k ≤ ⊥ :=
      (le_inf (hdeq ▸ hCk_le_D) (hCk_le_Z.trans hZ_le_O)).trans hdisj.le_bot
    exact hk_ne (le_bot_iff.mp hle_bot)
  · intro hmul0
    refine isNilpotentLieSuper_iff.mpr ⟨1, le_bot_iff.mp ?_⟩
    rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_zero, mulSubmodule_le_iff]
    intro u _ v _
    change unnormSuperComm 𝒜 mul u v ∈ (⊥ : Submodule K A)
    rw [hmul0, unnormSuperComm_zero]; exact zero_mem _

end MilnorSuperalgebras

end Papers.arxiv_2605_20775
