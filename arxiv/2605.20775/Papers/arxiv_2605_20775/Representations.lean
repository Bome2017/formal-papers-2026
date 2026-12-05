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
import PaperLib.LinearAlgebra.BilinearForm.Adjoint

/-!
# Representations and Associated Products of Pseudo-Euclidean Novikov Superalgebras

Formalization of the first part of Section 3.2 of Saïd Benayadi, Sofiane Bouarroudj, and Hamza El
Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`):

- Superspace direct sums (`semidirectGrading`), semi-direct product multiplication
  (`semidirectMul`, Definition `\ref{Def3.1}` / Eq. `\eqref{eq7}`), and representations of
  left-symmetric and left-Leibniz `L`-superalgebras (Definition `\ref{Def3.2}`, Proposition
  Eq. `\eqref{eq3.13}`, Proposition `\ref{Prop3.3}`, Proposition `\ref{Prop3.4}`, Remark L1289).
- Decomposition and reconstruction of even pseudo-Euclidean Novikov superalgebras from a
  pseudo-Euclidean Novikov algebra, a symplectic vector space, and a compatible representation
  (Remark L1294).
- The associated product `⋆` (`IsAssociatedProd`, `associatedProd`, Eq. `\eqref{produce associe}`),
  its identities (Proposition `\ref{Pr associe}`), the correspondence with `2`-step nilpotent Lie
  superalgebras (Proposition L1417), and the characterization of `⋆ = •` by super-anticommutativity
  (Remark L1447).

## Main declarations

- `Papers.arxiv_2605_20775.semidirectGrading`, `decompositionSemidirectGrading`,
  `IsHomogeneousAction`, `semidirectMul`, `IsLeftSymmSuperRep`, `IsLeftLeibnizLSuperRep`.
- `Papers.arxiv_2605_20775.isLeftSymmSuperRep_iff`,
  `Papers.arxiv_2605_20775.isLeftLeibnizLSuperRep_iff`,
  `Papers.arxiv_2605_20775.isLeftLeibnizLSuperRep_adjoint`.
- `Papers.arxiv_2605_20775.even_pseudoEuclideanNovikovSuper_decomposition`,
  `Papers.arxiv_2605_20775.evenOddCirc`,
  `Papers.arxiv_2605_20775.isPseudoEuclideanNovikovSuper_evenOddExtension`.
- `Papers.arxiv_2605_20775.IsAssociatedProd`, `associatedProd`,
  `IsAssociatedProd.isSuperSkewBilin`, `IsAssociatedProd.leftSymm_identity`,
  `IsAssociatedProd.star_star_eq_zero`, `IsAssociatedProd.mul_star_eq_zero`,
  `IsAssociatedProd.mul_star_comm`, `associatedLieSuperalgebra`,
  `isTwoStepNilpotentLieSuper_associated`,
  `isPseudoEuclideanNovikovSuper_of_twoStepNilpotentLieSuper`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 3.2 (lines
  1221–1454).

## Formalization Notes

- Remark L1447–1453 (with `[u, v]_• = u • v - (-1)^(|u||v|) v • u` from L528) claims that
  `⋆ = [·, ·]_•` iff `(A, •)` is super-anticommutative. In characteristic zero,
  super-anticommutativity is equivalent to `⋆ = •`, in which case `[·, ·]_• = 2 • ⋆`, so
  `⋆ = [·, ·]_•` fails on any nonzero super-anticommutative pseudo-Euclidean Novikov superalgebra
  (counterexample: `erratum_remark_L1452_counterexample` in `Errata.lean`).
- Proposition `\ref{Pr associe}`(b) uses the intended variable `w` from its proof rather than the
  typographic repetition `v` in its statement.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic helpers -/

private lemma map_units_smul_rep {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_lm_apply {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (u : ℤˣ) (f : M →ₗ[K] N) (x : M) : (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma snd_units_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (u : ℤˣ) (p : M × N) : (u • p).2 = u • p.2 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_eq_zero_iff_rep {M : Type*} [AddCommGroup M] (u : ℤˣ) {x : M} :
    u • x = 0 ↔ x = 0 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma eq_zero_of_eq_neg_rep {K : Type*} [Field K] [CharZero K] {x : K} (h : x = -x) :
    x = 0 :=
  (mul_eq_zero.mp (show (2 : K) * x = 0 by linear_combination h)).resolve_left two_ne_zero

private lemma ks_lemma11 (i j k m : ZMod 2) :
    koszulSign (i + j) k * koszulSign j m * koszulSign (i + m + j) k * koszulSign (i + m) j *
      koszulSign m k * koszulSign (i + k) j * koszulSign k j = 1 := by revert i j k m; decide
private lemma ks_assoc1 (i j k : ZMod 2) :
    koszulSign k (i + j) * (koszulSign (k + i) j * koszulSign k i) = koszulSign i j := by
  revert i j k; decide
private lemma ks_assoc2 (i j k : ZMod 2) :
    koszulSign k (i + j) * (koszulSign k i * koszulSign (i + k) j) = koszulSign i j := by
  revert i j k; decide
private lemma ks_assoc3 (i j k : ZMod 2) :
    koszulSign k (i + j) * (koszulSign k i * koszulSign k j) = 1 := by revert i j k; decide
private lemma ks_rep1 (i j k : ZMod 2) :
    koszulSign (i + j) k * koszulSign i j = koszulSign i (j + k) * koszulSign j k := by
  revert i j k; decide
private lemma ks_rep2 (i j k : ZMod 2) :
    koszulSign i j * koszulSign (j + i) k = koszulSign i (j + k) * koszulSign j k := by
  revert i j k; decide
private lemma ks_rep3 (i j k : ZMod 2) :
    koszulSign i j * koszulSign j (i + k) = koszulSign j k := by revert i j k; decide
private lemma ks_rep4 (i j k : ZMod 2) :
    koszulSign i j * (koszulSign (j + i) k * koszulSign j i) = koszulSign j k * koszulSign i k :=
  by revert i j k; decide
private lemma ks_skew (i j k : ZMod 2) :
    koszulSign i j * koszulSign (i + k) j = koszulSign j k := by revert i j k; decide
private lemma ks_anti (i j k : ZMod 2) :
    koszulSign (j + k) i * koszulSign j k * koszulSign j i * koszulSign (i + j) k = 1 := by
  revert i j k; decide
private lemma zmod2_add_ne_zero (i : ZMod 2) : i + (i + 1) ≠ 0 := by revert i; decide
private lemma zmod2_add_ne_zero' (i : ZMod 2) : (i + 1) + i ≠ 0 := by revert i; decide

private lemma split_hom {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] {P : A → Prop}
    (hadd : ∀ a b, P a → P b → P (a + b)) (hhom : ∀ i a, a ∈ 𝒜 i → P a) : ∀ x, P x := fun x ↦ by
  rw [← proj_zero_add_proj_one 𝒜 x]
  exact hadd _ _ (hhom 0 _ (proj_mem 𝒜 0 x)) (hhom 1 _ (proj_mem 𝒜 1 x))

private lemma split_hom₂ {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] {P : A → A → Prop}
    (haddL : ∀ a₁ a₂ b, P a₁ b → P a₂ b → P (a₁ + a₂) b)
    (haddR : ∀ a b₁ b₂, P a b₁ → P a b₂ → P a (b₁ + b₂))
    (hhom : ∀ i j a b, a ∈ 𝒜 i → b ∈ 𝒜 j → P a b) : ∀ x y, P x y :=
  split_hom 𝒜 (fun _ _ h1 h2 y ↦ haddL _ _ y (h1 y) (h2 y))
    (fun i a ha ↦ split_hom 𝒜 (haddR a) (fun j b hb ↦ hhom i j a b ha hb))

private lemma purelyEven_rel {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {P : ZMod 2 → ZMod 2 → M → N → Prop}
    (h00 : ∀ x y, P 0 0 x y) (h01 : ∀ x, P 0 1 x 0) (h10 : ∀ y, P 1 0 0 y) (h11 : P 1 1 0 0) :
    ∀ i j x y, x ∈ purelyEvenGrading K M i → y ∈ purelyEvenGrading K N j → P i j x y := by
  intro i j x y hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · exact h00 x y
  · rw [(mem_purelyEvenGrading_one_iff K N).mp hy]; exact h01 x
  · rw [(mem_purelyEvenGrading_one_iff K M).mp hx]; exact h10 y
  · rw [(mem_purelyEvenGrading_one_iff K M).mp hx, (mem_purelyEvenGrading_one_iff K N).mp hy]
    exact h11

private lemma mul_mul_eq_zero_of_isLeftLeibniz_isL {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (u v w : A) : mul (mul u v) w = 0 := by
  revert u v
  exact split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
    fun i j a b ha hb ↦ by
      rw [((isLeftLeibnizSuper_iff 𝒜).mp hL).2 _ _ _ _ ha hb w,
        ((isLSuper_iff 𝒜).mp hLs).2 _ _ _ _ ha hb w, sub_self]

private lemma isNovikovSuper_of_isLeftLeibniz_isL {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul) :
    IsNovikovSuper 𝒜 mul := by
  have h0 := mul_mul_eq_zero_of_isLeftLeibniz_isL hL hLs
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  rw [isNovikovSuper_iff, isLeftSymmSuper_iff, isRSuper_iff]
  refine ⟨⟨hmul, fun i j u v hu hv w ↦ ?_⟩, ⟨hmul, fun _ _ _ _ _ _ _ ↦ by rw [h0, h0, smul_zero]⟩⟩
  simp only [LinearMap.mulAssociator_apply, h0, zero_sub, smul_neg, neg_inj]
  exact ((isLSuper_iff 𝒜).mp hLs).2 i j u v hu hv w

private lemma mul_mul_eq_zero_of_isPseudoEuclideanNovikovSuper {K A : Type*} [Field K] [CharZero K]
    [AddCommGroup A] [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (u v w : A) : mul (mul u v) w = 0 := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  obtain ⟨_, hSy, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  obtain ⟨hLS, hR⟩ := (isNovikovSuper_iff 𝒜).mp hNov
  have hmul := ((isLeftSymmSuper_iff 𝒜).mp hLS).1
  have hR2 := ((isRSuper_iff 𝒜).mp hR).2
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  have hSy2 := isSuperSymmForm_iff.mp hSy
  refine hnd.1 _ ?_; revert u v w
  refine split_hom₂ 𝒜 (fun _ _ _ h1 h2 w z ↦ by simp [h1 w z, h2 w z])
    (fun _ _ _ h1 h2 w z ↦ by simp [h1 w z, h2 w z]) fun i j a b ha hb ↦
    split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
      fun k m c d hc hd ↦ ?_
  have hab : mul a b ∈ 𝒜 (i + j) := by simpa using hmul ha hb
  have hac : mul a c ∈ 𝒜 (i + k) := by simpa using hmul ha hc
  have had : mul a d ∈ 𝒜 (i + m) := by simpa using hmul ha hd
  have hadb : mul (mul a d) b ∈ 𝒜 (i + m + j) := by simpa using hmul had hb
  have h6 : B b (mul (mul a c) d) = -(koszulSign (i + k) j • B (mul (mul a c) b) d) := by
    rw [hSk _ _ _ _ hac hb d, smul_neg, smul_smul, koszulSign_mul_self, one_smul, neg_neg]
  refine eq_zero_of_eq_neg_rep ?_
  conv_lhs =>
    rw [hSk _ _ _ _ hab hc d, hR2 _ _ _ _ hb hd a, map_units_smul_rep, hSy2 _ _ _ _ hadb hc,
      hSk _ _ _ _ had hb c, hR2 _ _ _ _ hd hc a, map_units_smul_rep, h6,
      hR2 _ _ _ _ hc hb a, map_units_smul_rep, units_smul_lm_apply]
    simp only [smul_neg, neg_neg, smul_smul, ← mul_assoc, ks_lemma11, one_smul]

private lemma isLeftLeibniz_and_isL_of_isPseudoEuclideanNovikovSuper {K A : Type*} [Field K]
    [CharZero K] [AddCommGroup A] [Module K A] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    IsLeftLeibnizSuper 𝒜 mul ∧ IsLSuper 𝒜 mul := by
  have h0 := mul_mul_eq_zero_of_isPseudoEuclideanNovikovSuper hPN
  have ⟨hmul, hLS2⟩ := (isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp
    ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).2.1).1
  have hL : IsLSuper 𝒜 mul := (isLSuper_iff 𝒜).mpr ⟨hmul, fun i j u v hu hv w ↦ by
    have hls := hLS2 i j u v hu hv w
    simp only [LinearMap.mulAssociator_apply, h0, zero_sub, smul_neg, neg_inj] at hls; exact hls⟩
  exact ⟨(isLeftLeibnizSuper_iff 𝒜).mpr ⟨hmul, fun i j u v hu hv w ↦ by
    rw [h0, ((isLSuper_iff 𝒜).mp hL).2 i j u v hu hv w, sub_self]⟩, hL⟩

/-! ### Superspace direct sum grading and homogeneous actions -/

section SemidirectGrading

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]

/-- Canonical superspace direct-sum grading on `A × V` given by `(A ⊕ V)_i = A_i × V_i`. -/
def semidirectGrading (𝒜 : ZMod 2 → Submodule K A) (𝒱 : ZMod 2 → Submodule K V)
    (i : ZMod 2) : Submodule K (A × V) := (𝒜 i).prod (𝒱 i)

theorem semidirectGrading_def (𝒜 : ZMod 2 → Submodule K A) (𝒱 : ZMod 2 → Submodule K V)
    (i : ZMod 2) : semidirectGrading 𝒜 𝒱 i = (𝒜 i).prod (𝒱 i) := by rfl

@[simp] theorem mem_semidirectGrading_iff {𝒜 : ZMod 2 → Submodule K A}
    {𝒱 : ZMod 2 → Submodule K V} {i : ZMod 2} {p : A × V} :
    p ∈ semidirectGrading 𝒜 𝒱 i ↔ p.1 ∈ 𝒜 i ∧ p.2 ∈ 𝒱 i := Iff.rfl

/-- Computable internal `ZMod 2`-decomposition on `A × V` along `semidirectGrading 𝒜 𝒱`. -/
@[instance_reducible]
def decompositionSemidirectGrading (𝒜 : ZMod 2 → Submodule K A) (𝒱 : ZMod 2 → Submodule K V)
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition 𝒱] :
    DirectSum.Decomposition (semidirectGrading 𝒜 𝒱) :=
  let p (i : ZMod 2) : (A × V) →ₗ[K] ↥(semidirectGrading 𝒜 𝒱 i) :=
    { toFun := fun x ↦ ⟨(proj 𝒜 i x.1, proj 𝒱 i x.2), ⟨proj_mem 𝒜 i x.1, proj_mem 𝒱 i x.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  DirectSum.Decomposition.ofLinearMap (semidirectGrading 𝒜 𝒱)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(semidirectGrading 𝒜 𝒱 i)) 0).comp (p 0) +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(semidirectGrading 𝒜 𝒱 i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ Prod.ext (by simp [p]) (by simp [p]))
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show p 0 y.1 = y from Subtype.ext (Prod.ext
          (proj_of_mem_same 𝒜 y.2.1) (proj_of_mem_same 𝒱 y.2.2)),
          show p 1 y.1 = 0 from Subtype.ext (Prod.ext
          (proj_of_mem_ne 𝒜 y.2.1 (by decide)) (proj_of_mem_ne 𝒱 y.2.2 (by decide))),
          map_zero, add_zero]
      · rw [show p 0 y.1 = 0 from Subtype.ext (Prod.ext
          (proj_of_mem_ne 𝒜 y.2.1 (by decide)) (proj_of_mem_ne 𝒱 y.2.2 (by decide))),
          show p 1 y.1 = y from Subtype.ext (Prod.ext
          (proj_of_mem_same 𝒜 y.2.1) (proj_of_mem_same 𝒱 y.2.2)), map_zero, zero_add])

/-- Coordinate formula for the homogeneous projection on `semidirectGrading 𝒜 𝒱`. -/
@[simp] theorem proj_semidirectGrading_apply (𝒜 : ZMod 2 → Submodule K A)
    (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition 𝒱]
    [DirectSum.Decomposition (semidirectGrading 𝒜 𝒱)] (i : ZMod 2) (x : A × V) :
    proj (semidirectGrading 𝒜 𝒱) i x = (proj 𝒜 i x.1, proj 𝒱 i x.2) := by
  have hx := proj_zero_add_proj_one (semidirectGrading 𝒜 𝒱) x
  have h0 := proj_mem (semidirectGrading 𝒜 𝒱) 0 x
  have h1 := proj_mem (semidirectGrading 𝒜 𝒱) 1 x
  rcases eq_zero_or_eq_one i with rfl | rfl <;> refine Prod.ext ?_ ?_
  · change _ = proj 𝒜 0 x.1; rw [← congrArg Prod.fst hx, Prod.fst_add, map_add,
      proj_of_mem_same 𝒜 h0.1, proj_of_mem_ne 𝒜 h1.1 (by decide), add_zero]
  · change _ = proj 𝒱 0 x.2; rw [← congrArg Prod.snd hx, Prod.snd_add, map_add,
      proj_of_mem_same 𝒱 h0.2, proj_of_mem_ne 𝒱 h1.2 (by decide), add_zero]
  · change _ = proj 𝒜 1 x.1; rw [← congrArg Prod.fst hx, Prod.fst_add, map_add,
      proj_of_mem_ne 𝒜 h0.1 (by decide), proj_of_mem_same 𝒜 h1.1, zero_add]
  · change _ = proj 𝒱 1 x.2; rw [← congrArg Prod.snd hx, Prod.snd_add, map_add,
      proj_of_mem_ne 𝒱 h0.2 (by decide), proj_of_mem_same 𝒱 h1.2, zero_add]

/-- A linear map `φ : A →ₗ[K] V →ₗ[K] V` has parity `d : ZMod 2` if `φ (𝒜 i) (𝒱 j) ⊆ 𝒱 (i + j + d)`
for all `i, j : ZMod 2`. Even actions have `d = 0`. -/
def IsHomogeneousAction (𝒜 : ZMod 2 → Submodule K A) (𝒱 : ZMod 2 → Submodule K V)
    (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃u : A⦄ ⦃x : V⦄, u ∈ 𝒜 i → x ∈ 𝒱 j → φ u x ∈ 𝒱 (i + j + d)

theorem isHomogeneousAction_def (𝒜 : ZMod 2 → Submodule K A) (𝒱 : ZMod 2 → Submodule K V)
    (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) :
    IsHomogeneousAction 𝒜 𝒱 d φ =
      (∀ ⦃i j : ZMod 2⦄ ⦃u : A⦄ ⦃x : V⦄, u ∈ 𝒜 i → x ∈ 𝒱 j → φ u x ∈ 𝒱 (i + j + d)) := by rfl

@[simp] theorem isHomogeneousAction_iff {𝒜 : ZMod 2 → Submodule K A}
    {𝒱 : ZMod 2 → Submodule K V} {d : ZMod 2} {φ : A →ₗ[K] V →ₗ[K] V} :
    IsHomogeneousAction 𝒜 𝒱 d φ ↔
      ∀ (i j : ZMod 2) (u : A) (x : V), u ∈ 𝒜 i → x ∈ 𝒱 j → φ u x ∈ 𝒱 (i + j + d) :=
  ⟨fun h _ _ _ _ hu hx ↦ h hu hx, fun h _ _ _ _ hu hx ↦ h _ _ _ _ hu hx⟩

/-- Negation preserves homogeneity of an action. -/
theorem IsHomogeneousAction.neg {𝒜 : ZMod 2 → Submodule K A} {𝒱 : ZMod 2 → Submodule K V}
    {d : ZMod 2} {φ : A →ₗ[K] V →ₗ[K] V} (hφ : IsHomogeneousAction 𝒜 𝒱 d φ) :
    IsHomogeneousAction 𝒜 𝒱 d (-φ) := fun _ _ _ _ hu hx ↦ by
  simpa only [LinearMap.neg_apply] using neg_mem (hφ hu hx)

/-- Left multiplication `mul` of an even superalgebra product is an even action on `A`. -/
theorem isHomogeneousAction_zero_mul {𝒜 : ZMod 2 → Submodule K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) : IsHomogeneousAction 𝒜 𝒜 0 mul :=
  fun _ _ _ _ hu hv ↦ hmul hu hv

/-- Right multiplication of an even superalgebra product is an even action on `A`. -/
theorem isHomogeneousAction_zero_rightMul {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) :
    IsHomogeneousAction 𝒜 𝒜 0 (rightMul 𝒜 mul) := fun i j u v hu hv ↦ by
  rw [rightMul_apply_of_mem 𝒜 mul hu hv, koszulSign_smul_eq_ite]
  have hvu : mul v u ∈ 𝒜 (i + j + 0) := by simpa [add_comm] using hmul hv hu
  split_ifs <;> [exact neg_mem hvu; exact hvu]

end SemidirectGrading

/-! ### Semi-direct product and representations (Definitions 3.1–3.2, Propositions 3.3–3.4) -/

section Representations

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
variable (𝒜 : ZMod 2 → Submodule K A) (𝒱 : ZMod 2 → Submodule K V)
variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition 𝒱]

/-- Semi-direct product multiplication `*` on `A ⊕ V` (Definition `\ref{Def3.1}`, Eq.
`\eqref{eq7}`): `(u + x) * (v + y) = u • v + l(u)(y) + (-1)^(|x||v|) r(v)(x)`. -/
def semidirectMul (mul : A →ₗ[K] A →ₗ[K] A) (r l : A →ₗ[K] V →ₗ[K] V) :
    (A × V) →ₗ[K] (A × V) →ₗ[K] (A × V) :=
  LinearMap.mk₂ K
    (fun p q ↦ (mul p.1 q.1,
      l p.1 q.2 + r q.1 (proj 𝒱 0 p.2) + r (parityInvolution 𝒜 q.1) (proj 𝒱 1 p.2)))
    (fun _ _ _ ↦ Prod.ext (by simp) (by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add]))
    (fun _ _ _ ↦ Prod.ext (by simp) (by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add]))

theorem semidirectMul_def (mul : A →ₗ[K] A →ₗ[K] A) (r l : A →ₗ[K] V →ₗ[K] V) (p q : A × V) :
    semidirectMul 𝒜 𝒱 mul r l p q = (mul p.1 q.1,
      l p.1 q.2 + r q.1 (proj 𝒱 0 p.2) + r (parityInvolution 𝒜 q.1) (proj 𝒱 1 p.2)) := by rfl

/-- Evaluation of `semidirectMul` on homogeneous `x ∈ 𝒱 i` and `v ∈ 𝒜 j`. -/
theorem semidirectMul_apply_of_mem (mul : A →ₗ[K] A →ₗ[K] A) (r l : A →ₗ[K] V →ₗ[K] V)
    {i j : ZMod 2} {u v : A} {x y : V} (hx : x ∈ 𝒱 i) (hv : v ∈ 𝒜 j) :
    semidirectMul 𝒜 𝒱 mul r l (u, x) (v, y) = (mul u v, l u y + koszulSign i j • r v x) := by
  rw [semidirectMul_def]; refine Prod.ext rfl ?_
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [proj_of_mem_same 𝒱 hx, proj_of_mem_ne (j := 1) 𝒱 hx (by decide)]; simp
  · rw [proj_of_mem_same 𝒱 hx, proj_of_mem_ne (j := 1) 𝒱 hx (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) 𝒱 hx (by decide), proj_of_mem_same 𝒱 hx,
      parityInvolution_of_mem_zero 𝒜 hv]; simp
  · rw [proj_of_mem_ne (j := 0) 𝒱 hx (by decide), proj_of_mem_same 𝒱 hx,
      parityInvolution_of_mem_one 𝒜 hv]; simp

/-- The semi-direct product `semidirectMul 𝒜 𝒱 mul r l` is an even superalgebra product if and
only if `mul` is even and both `r` and `l` are even actions. -/
theorem isHomogeneousBilinearMap_semidirectMul_iff {mul : A →ₗ[K] A →ₗ[K] A}
    {r l : A →ₗ[K] V →ₗ[K] V} :
    IsHomogeneousBilinearMap (semidirectGrading 𝒜 𝒱) 0 (semidirectMul 𝒜 𝒱 mul r l) ↔
      IsHomogeneousBilinearMap 𝒜 0 mul ∧ IsHomogeneousAction 𝒜 𝒱 0 r ∧
        IsHomogeneousAction 𝒜 𝒱 0 l := by
  constructor
  · intro h
    refine ⟨fun i j u v hu hv ↦ ?_, fun i j u x hu hx ↦ ?_, fun i j u x hu hx ↦ ?_⟩
    · simpa [semidirectMul_def] using
        (h (i := i) (j := j) (x := (u, 0)) (y := (v, 0)) ⟨hu, zero_mem _⟩ ⟨hv, zero_mem _⟩).1
    · have hm := h (i := j) (j := i) (x := (0, x)) (y := (u, 0)) ⟨zero_mem _, hx⟩ ⟨hu, zero_mem _⟩
      rw [semidirectMul_apply_of_mem 𝒜 𝒱 mul r l hx hu] at hm
      have h2 : koszulSign j i • r u x ∈ 𝒱 (i + j + 0) := by simpa [add_comm] using hm.2
      rw [koszulSign_smul_eq_ite] at h2; split_ifs at h2 <;> [simpa using neg_mem h2; exact h2]
    · have hm := h (i := i) (j := j) (x := (u, 0)) (y := (0, x)) ⟨hu, zero_mem _⟩ ⟨zero_mem _, hx⟩
      rw [semidirectMul_apply_of_mem 𝒜 𝒱 mul r l (zero_mem (𝒱 i)) (zero_mem (𝒜 j))] at hm
      simpa using hm.2
  · rintro ⟨hmul, hr, hl⟩ i j ⟨u, x⟩ ⟨v, y⟩ ⟨hu, hx⟩ ⟨hv, hy⟩
    rw [semidirectMul_apply_of_mem 𝒜 𝒱 mul r l hx hv, mem_semidirectGrading_iff]
    refine ⟨hmul hu hv, add_mem (hl hu hy) ?_⟩
    have hr' : r v x ∈ 𝒱 (i + j + 0) := by simpa [add_comm] using hr hv hx
    rw [koszulSign_smul_eq_ite]; split_ifs <;> [exact neg_mem hr'; exact hr']

/-- Representation `(r, l)` of a left-symmetric superalgebra `(A, mul)` on `(V, 𝒱)`
(Definition `\ref{Def3.1}`): `(A ⊕ V, *)` is a left-symmetric superalgebra. -/
def IsLeftSymmSuperRep (mul : A →ₗ[K] A →ₗ[K] A) (r l : A →ₗ[K] V →ₗ[K] V) : Prop :=
  IsLeftSymmSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l)

theorem isLeftSymmSuperRep_def (mul : A →ₗ[K] A →ₗ[K] A) (r l : A →ₗ[K] V →ₗ[K] V) :
    IsLeftSymmSuperRep 𝒜 𝒱 mul r l =
      IsLeftSymmSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l) := by rfl

@[simp] theorem isLeftSymmSuperRep_iff_semidirect {mul : A →ₗ[K] A →ₗ[K] A}
    {r l : A →ₗ[K] V →ₗ[K] V} :
    IsLeftSymmSuperRep 𝒜 𝒱 mul r l ↔
      IsLeftSymmSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l) := Iff.rfl

/-- Representation `(r, l)` of a left-Leibniz `L`-superalgebra `(A, mul)` on `(V, 𝒱)`
(Definition `\ref{Def3.2}`): `(A ⊕ V, *)` is a left-Leibniz `L`-superalgebra. -/
def IsLeftLeibnizLSuperRep (mul : A →ₗ[K] A →ₗ[K] A) (r l : A →ₗ[K] V →ₗ[K] V) : Prop :=
  IsLeftLeibnizSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l) ∧
    IsLSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l)

theorem isLeftLeibnizLSuperRep_def (mul : A →ₗ[K] A →ₗ[K] A) (r l : A →ₗ[K] V →ₗ[K] V) :
    IsLeftLeibnizLSuperRep 𝒜 𝒱 mul r l =
      (IsLeftLeibnizSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l) ∧
        IsLSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l)) := by rfl

@[simp] theorem isLeftLeibnizLSuperRep_iff_semidirect {mul : A →ₗ[K] A →ₗ[K] A}
    {r l : A →ₗ[K] V →ₗ[K] V} :
    IsLeftLeibnizLSuperRep 𝒜 𝒱 mul r l ↔
      IsLeftLeibnizSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l) ∧
        IsLSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l) := Iff.rfl

private lemma semidirectMul_mul_left_of_mem {mul : A →ₗ[K] A →ₗ[K] A} {r l : A →ₗ[K] V →ₗ[K] V}
    (hr : IsHomogeneousAction 𝒜 𝒱 0 r) (hl : IsHomogeneousAction 𝒜 𝒱 0 l)
    {i j k : ZMod 2} {u v w : A} {x y z : V}
    (hu : u ∈ 𝒜 i) (hx : x ∈ 𝒱 i) (hv : v ∈ 𝒜 j) (hy : y ∈ 𝒱 j) (hw : w ∈ 𝒜 k) :
    semidirectMul 𝒜 𝒱 mul r l (semidirectMul 𝒜 𝒱 mul r l (u, x) (v, y)) (w, z) =
      (mul (mul u v) w, l (mul u v) z + koszulSign (i + j) k • r w (l u y) +
        (koszulSign (i + j) k * koszulSign i j) • r w (r v x)) := by
  have hmem : l u y + koszulSign i j • r v x ∈ 𝒱 (i + j) := by
    refine add_mem (by simpa using hl hu hy) ?_
    have hr' : r v x ∈ 𝒱 (i + j) := by simpa [add_comm] using hr hv hx
    rw [koszulSign_smul_eq_ite]; split_ifs <;> [exact neg_mem hr'; exact hr']
  rw [semidirectMul_apply_of_mem 𝒜 𝒱 mul r l hx hv, semidirectMul_apply_of_mem 𝒜 𝒱 mul r l hmem hw]
  exact Prod.ext rfl (by rw [map_add, map_units_smul_rep, smul_add, smul_smul, add_assoc])

private lemma semidirectMul_mul_right_of_mem {mul : A →ₗ[K] A →ₗ[K] A} {r l : A →ₗ[K] V →ₗ[K] V}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) {i j k : ZMod 2} {u v w : A} {x y z : V}
    (hx : x ∈ 𝒱 i) (hv : v ∈ 𝒜 j) (hy : y ∈ 𝒱 j) (hw : w ∈ 𝒜 k) :
    semidirectMul 𝒜 𝒱 mul r l (u, x) (semidirectMul 𝒜 𝒱 mul r l (v, y) (w, z)) =
      (mul u (mul v w),
        l u (l v z) + koszulSign j k • l u (r w y) + koszulSign i (j + k) • r (mul v w) x) := by
  rw [semidirectMul_apply_of_mem 𝒜 𝒱 mul r l hy hw,
    semidirectMul_apply_of_mem 𝒜 𝒱 mul r l hx (by simpa using hmul hv hw)]
  exact Prod.ext rfl (by rw [map_add, map_units_smul_rep, add_assoc])

/-- **Proposition (L1247, Eq. `\eqref{eq3.13}`):** For a left-symmetric superalgebra `(A, mul)` and
even linear maps `r, l : A → End(V)`, `(r, l)` is a representation of `A` on `V` if and only if
`l([u, v]•) = [l(u), l(v)]` and `r(u • v) - (-1)^(|u||v|) r(v) ∘ r(u) = [l(u), r(v)]`. -/
theorem isLeftSymmSuperRep_iff {mul : A →ₗ[K] A →ₗ[K] A} {r l : A →ₗ[K] V →ₗ[K] V}
    (hLS : IsLeftSymmSuper 𝒜 mul) (hr : IsHomogeneousAction 𝒜 𝒱 0 r)
    (hl : IsHomogeneousAction 𝒜 𝒱 0 l) :
    IsLeftSymmSuperRep 𝒜 𝒱 mul r l ↔
      ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j →
        l (unnormSuperComm 𝒜 mul u v) = supercommutator i j (l u) (l v) ∧
          r (mul u v) - koszulSign i j • (r v).comp (r u) = supercommutator i j (l u) (r v) := by
  obtain ⟨hmul, hLS2⟩ := (isLeftSymmSuper_iff 𝒜).mp hLS
  have heven := (isHomogeneousBilinearMap_semidirectMul_iff 𝒜 𝒱).mpr ⟨hmul, hr, hl⟩
  rw [isLeftSymmSuperRep_iff_semidirect, isLeftSymmSuper_iff]
  constructor
  · rintro ⟨_, hrep⟩ i j u v hu hv
    refine ⟨linearMap_ext_of_mem 𝒱 fun k z _ ↦ ?_, linearMap_ext_of_mem 𝒱 fun k x hx ↦ ?_⟩
    · have h2 := congrArg Prod.snd (hrep i j (u, 0) (v, 0) ⟨hu, zero_mem _⟩ ⟨hv, zero_mem _⟩ (0, z))
      simp only [LinearMap.mulAssociator_apply] at h2
      rw [semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl hu (zero_mem _) hv (zero_mem _) (zero_mem (𝒜 k)),
        semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul (zero_mem (𝒱 i)) hv (zero_mem _) (zero_mem (𝒜 k)),
        semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl hv (zero_mem _) hu (zero_mem _) (zero_mem (𝒜 k)),
        semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul (zero_mem (𝒱 j)) hu (zero_mem _) (zero_mem (𝒜 k))]
        at h2
      simp only [Prod.snd_sub, snd_units_smul, map_zero, smul_zero, add_zero, smul_sub] at h2
      rw [unnormSuperComm_apply_of_mem 𝒜 mul hu hv, map_sub, map_units_smul_rep,
        LinearMap.sub_apply, supercommutator_linearMap_apply, units_smul_lm_apply]
      exact sub_eq_sub_iff_sub_eq_sub.mpr h2
    · have h2 := congrArg Prod.snd (hrep k i (0, x) (u, 0) ⟨zero_mem _, hx⟩ ⟨hu, zero_mem _⟩ (v, 0))
      simp only [LinearMap.mulAssociator_apply] at h2
      rw [semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl (zero_mem _) hx hu (zero_mem _) hv,
        semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul hx hu (zero_mem _) hv,
        semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl hu (zero_mem _) (zero_mem _) hx hv,
        semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul (zero_mem (𝒱 i)) (zero_mem _) hx hv] at h2
      simp only [Prod.snd_sub, snd_units_smul, map_zero, LinearMap.zero_apply, smul_zero,
        zero_add, add_zero] at h2
      have hscale := congrArg (fun a ↦ -(koszulSign k (i + j) • a)) h2
      simp only [smul_sub, smul_smul, neg_sub, koszulSign_mul_self, one_smul] at hscale
      rw [ks_assoc1, ks_assoc2, ks_assoc3, one_smul] at hscale
      simpa [supercommutator_linearMap_apply, units_smul_lm_apply] using hscale
  · intro hcond
    refine ⟨heven, fun i j ⟨u, x⟩ ⟨v, y⟩ ⟨hu, hx⟩ ⟨hv, hy⟩ ↦ ?_⟩
    let _ := decompositionSemidirectGrading 𝒜 𝒱
    refine split_hom (semidirectGrading 𝒜 𝒱)
      (fun _ _ h1 h2 ↦ by
        simp only [LinearMap.mulAssociator_apply, map_add] at h1 h2 ⊢
        rw [add_sub_add_comm, h1, h2, ← smul_add, ← add_sub_add_comm])
      fun k ⟨w', z'⟩ ⟨hw', _⟩ ↦ ?_
    simp only [LinearMap.mulAssociator_apply]
    rw [semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl hu hx hv hy hw',
      semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul hx hv hy hw',
      semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl hv hy hu hx hw',
      semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul hy hu hx hw']
    refine Prod.ext (hLS2 i j u v hu hv w') ?_
    have hcz : l (mul u v) z' - l u (l v z') =
        koszulSign i j • (l (mul v u) z' - l v (l u z')) := by
      have h1 := LinearMap.congr_fun (hcond hu hv).1 z'
      rw [unnormSuperComm_apply_of_mem 𝒜 mul hu hv, map_sub, map_units_smul_rep,
        LinearMap.sub_apply, supercommutator_linearMap_apply, units_smul_lm_apply] at h1
      rw [smul_sub]; exact sub_eq_sub_iff_sub_eq_sub.mp h1
    have hcx : (koszulSign (i + j) k * koszulSign i j) • r w' (r v x) -
          koszulSign i (j + k) • r (mul v w') x =
        koszulSign i j • (koszulSign (j + i) k • r w' (l v x) - koszulSign i k • l v (r w' x)) := by
      have h2 := congrArg (fun a ↦ -(koszulSign i (j + k) • a))
        (LinearMap.congr_fun (hcond hv hw').2 x)
      simp only [LinearMap.sub_apply, supercommutator_linearMap_apply, units_smul_lm_apply,
        LinearMap.comp_apply, smul_sub, neg_sub, smul_smul] at h2
      rw [smul_sub, smul_smul, smul_smul, ks_rep1, ks_rep2, ← koszulSign_add_right]; exact h2
    have hcy : koszulSign (i + j) k • r w' (l u y) - koszulSign j k • l u (r w' y) =
        koszulSign i j • ((koszulSign (j + i) k * koszulSign j i) • r w' (r u y) -
          koszulSign j (i + k) • r (mul u w') y) := by
      have h2 := congrArg (fun a ↦ -(koszulSign j k • a))
        (LinearMap.congr_fun (hcond hu hw').2 y).symm
      simp only [LinearMap.sub_apply, supercommutator_linearMap_apply, units_smul_lm_apply,
        LinearMap.comp_apply, smul_sub, neg_sub, smul_smul] at h2
      rw [smul_sub, smul_smul, smul_smul, ks_rep4, ks_rep3,
        show koszulSign (i + j) k = koszulSign j k * koszulSign i k by
          rw [koszulSign_add_left, mul_comm]]; exact h2
    simp only [Prod.snd_sub, snd_units_smul, smul_add, smul_sub] at hcz hcx hcy ⊢
    calc _ = (l (mul u v) z' - l u (l v z')) +
          (koszulSign (i + j) k • r w' (l u y) - koszulSign j k • l u (r w' y)) +
          ((koszulSign (i + j) k * koszulSign i j) • r w' (r v x) -
            koszulSign i (j + k) • r (mul v w') x) := by abel
      _ = (koszulSign i j • l (mul v u) z' - koszulSign i j • l v (l u z')) +
          (koszulSign i j • (koszulSign (j + i) k * koszulSign j i) • r w' (r u y) -
            koszulSign i j • koszulSign j (i + k) • r (mul u w') y) +
          (koszulSign i j • koszulSign (j + i) k • r w' (l v x) -
            koszulSign i j • koszulSign i k • l v (r w' x)) := by rw [hcz, hcy, hcx]
      _ = _ := by abel

/-- **Proposition `\ref{Prop3.3}` (Eq. `\eqref{eq3.13b}`):** For a left-Leibniz `L`-superalgebra
`(A, mul)` and even linear maps `r, l : A → End(V)`, `(r, l)` is a representation of `A` on `V`
if and only if `[l(u), l(v)] = 0`, `l(u) ∘ r(v) = r(u • v)`, `l(u • v) = 0`, `r(u) ∘ r(v) = 0`,
and `r(u) ∘ l(v) = 0`. -/
theorem isLeftLeibnizLSuperRep_iff {mul : A →ₗ[K] A →ₗ[K] A} {r l : A →ₗ[K] V →ₗ[K] V}
    (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (hr : IsHomogeneousAction 𝒜 𝒱 0 r) (hl : IsHomogeneousAction 𝒜 𝒱 0 l) :
    IsLeftLeibnizLSuperRep 𝒜 𝒱 mul r l ↔
      (∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → supercommutator i j (l u) (l v) = 0) ∧
        (∀ u v : A, (l u).comp (r v) = r (mul u v)) ∧ (∀ u v : A, l (mul u v) = 0) ∧
        (∀ u v : A, (r u).comp (r v) = 0) ∧ (∀ u v : A, (r u).comp (l v) = 0) := by
  let _ := decompositionSemidirectGrading 𝒜 𝒱
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  have hLs2 := ((isLSuper_iff 𝒜).mp hLs).2
  have heven := (isHomogeneousBilinearMap_semidirectMul_iff 𝒜 𝒱).mpr ⟨hmul, hr, hl⟩
  have hmul0 := mul_mul_eq_zero_of_isLeftLeibniz_isL hL hLs
  rw [isLeftLeibnizLSuperRep_iff_semidirect]
  constructor
  · rintro ⟨hLeib, hLrep⟩
    have hLrep2 := ((isLSuper_iff _).mp hLrep).2
    have hzero := mul_mul_eq_zero_of_isLeftLeibniz_isL hLeib hLrep
    refine ⟨fun i j u v hu hv ↦ linearMap_ext_of_mem 𝒱 fun k z _ ↦ ?_,
      split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [LinearMap.add_comp, h1, h2])
        (fun _ _ _ h1 h2 ↦ by simp [LinearMap.comp_add, h1, h2])
        fun i j a b ha hb ↦ linearMap_ext_of_mem 𝒱 fun k x hx ↦ ?_,
      fun u v ↦ LinearMap.ext fun z ↦ by
        simpa [semidirectMul_def] using congrArg Prod.snd (hzero (u, 0) (v, 0) (0, z)),
      split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [LinearMap.add_comp, h1, h2])
        (fun _ _ _ h1 h2 ↦ by simp [LinearMap.comp_add, h1, h2])
        fun i j a b ha hb ↦ linearMap_ext_of_mem 𝒱 fun k x hx ↦ ?_,
      split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [LinearMap.add_comp, h1, h2])
        (fun _ _ _ h1 h2 ↦ by simp [LinearMap.comp_add, h1, h2])
        fun i j a b ha hb ↦ linearMap_ext_of_mem 𝒱 fun k y hy ↦ ?_⟩
    · have h := congrArg Prod.snd
        (hLrep2 i j (u, 0) (v, 0) ⟨hu, zero_mem _⟩ ⟨hv, zero_mem _⟩ (0, z))
      rw [semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul (zero_mem (𝒱 i)) hv (zero_mem _) (zero_mem (𝒜 k)),
        semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul (zero_mem (𝒱 j)) hu (zero_mem _) (zero_mem (𝒜 k))]
        at h
      simp only [snd_units_smul, map_zero, smul_zero, add_zero] at h
      rw [supercommutator_linearMap_apply, h, sub_self, LinearMap.zero_apply]
    · have h := congrArg Prod.snd
        (hLrep2 k i (0, x) (a, 0) ⟨zero_mem _, hx⟩ ⟨ha, zero_mem _⟩ (b, 0))
      rw [semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul hx ha (zero_mem _) hb,
        semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul (zero_mem (𝒱 i)) (zero_mem _) hx hb] at h
      simp only [snd_units_smul, map_zero, LinearMap.zero_apply, smul_zero, zero_add, add_zero,
        smul_smul, ← koszulSign_add_right] at h
      simpa only [LinearMap.comp_apply, smul_smul, koszulSign_mul_self, one_smul] using
        (congrArg (fun t ↦ koszulSign k (i + j) • t) h).symm
    · have h := congrArg Prod.snd (hzero (0, x) (b, 0) (a, 0))
      rw [semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl (zero_mem _) hx hb (zero_mem _) ha] at h
      simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_add, Prod.snd_zero] at h
      exact (units_smul_eq_zero_iff_rep _).mp h
    · have h := congrArg Prod.snd (hzero (b, 0) (0, y) (a, 0))
      rw [semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl hb (zero_mem _) (zero_mem _) hy ha] at h
      simp only [map_zero, smul_zero, zero_add, add_zero, Prod.snd_zero] at h
      exact (units_smul_eq_zero_iff_rep _).mp h
  · rintro ⟨hll, hlr, hlm, hrr, hrl⟩
    have hLrep : IsLSuper (semidirectGrading 𝒜 𝒱) (semidirectMul 𝒜 𝒱 mul r l) :=
      (isLSuper_iff _).mpr ⟨heven, fun i j ⟨u, x⟩ ⟨v, y⟩ ⟨hu, hx⟩ ⟨hv, hy⟩ ↦
        split_hom (semidirectGrading 𝒜 𝒱) (fun _ _ h1 h2 ↦ by simp [h1, h2])
          fun k ⟨w', z'⟩ ⟨hw', _⟩ ↦ by
            rw [semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul hx hv hy hw',
              semidirectMul_mul_right_of_mem 𝒜 𝒱 hmul hy hu hx hw']
            refine Prod.ext (hLs2 i j u v hu hv w') ?_
            have hz1 : l u (l v z') = koszulSign i j • l v (l u z') := by
              have h := LinearMap.congr_fun (hll hu hv) z'
              rw [supercommutator_linearMap_apply, LinearMap.zero_apply] at h
              exact sub_eq_zero.mp h
            have hy1 : l u (r w' y) = r (mul u w') y := LinearMap.congr_fun (hlr u w') y
            have hx1 : l v (r w' x) = r (mul v w') x := LinearMap.congr_fun (hlr v w') x
            simp only [snd_units_smul, smul_add, smul_smul, ← koszulSign_add_right, ks_rep3,
              hz1, hy1, hx1]; abel⟩
    refine ⟨(isLeftLeibnizSuper_iff _).mpr ⟨heven, fun i j ⟨u, x⟩ ⟨v, y⟩ ⟨hu, hx⟩ ⟨hv, hy⟩ p ↦ ?_⟩,
      hLrep⟩
    rw [((isLSuper_iff _).mp hLrep).2 i j (u, x) (v, y) ⟨hu, hx⟩ ⟨hv, hy⟩ p, sub_self]
    revert p
    refine split_hom (semidirectGrading 𝒜 𝒱) (fun _ _ h1 h2 ↦ by simp [h1, h2])
      fun k ⟨w', z'⟩ ⟨hw', _⟩ ↦ ?_
    rw [semidirectMul_mul_left_of_mem 𝒜 𝒱 hr hl hu hx hv hy hw']
    refine Prod.ext (hmul0 u v w') ?_
    have hrl' : r w' (l u y) = 0 := LinearMap.congr_fun (hrl w' u) y
    have hrr' : r w' (r v x) = 0 := LinearMap.congr_fun (hrr w' v) x
    simp [hlm u v, hrl', hrr']

/-- **Proposition `\ref{Prop3.4}`:** For any left-Leibniz `L`-superalgebra `(A, mul)`, the pair
`(R•, L•)` of right and left multiplication operators is a representation of `A` on `A`
(the adjoint / regular representation). -/
theorem isLeftLeibnizLSuperRep_adjoint {mul : A →ₗ[K] A →ₗ[K] A}
    (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul) :
    IsLeftLeibnizLSuperRep 𝒜 𝒜 mul (rightMul 𝒜 mul) mul := by
  have h0 := mul_mul_eq_zero_of_isLeftLeibniz_isL hL hLs
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  have hLs2 := ((isLSuper_iff 𝒜).mp hLs).2
  rw [isLeftLeibnizLSuperRep_iff 𝒜 𝒜 hL hLs (isHomogeneousAction_zero_rightMul hmul)
    (isHomogeneousAction_zero_mul hmul)]
  refine ⟨fun i j u v hu hv ↦ LinearMap.ext fun w ↦ by
      rw [supercommutator_linearMap_apply, hLs2 i j u v hu hv w, sub_self, LinearMap.zero_apply],
    split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [LinearMap.add_comp, h1, h2])
      (fun _ _ _ h1 h2 ↦ by simp [LinearMap.comp_add, h1, h2])
      fun i j a b ha hb ↦ linearMap_ext_of_mem 𝒜 fun k w hw ↦ by
        rw [LinearMap.comp_apply, rightMul_apply_of_mem 𝒜 mul hb hw,
          rightMul_apply_of_mem 𝒜 mul (by simpa using hmul ha hb) hw, map_units_smul_rep,
          hLs2 _ _ _ _ ha hw b, smul_smul, koszulSign_add_left, mul_comm (koszulSign _ k)],
    fun u v ↦ LinearMap.ext (h0 u v),
    split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [LinearMap.add_comp, h1, h2])
      (fun _ _ _ h1 h2 ↦ by simp [LinearMap.comp_add, h1, h2])
      fun i j a b ha hb ↦ linearMap_ext_of_mem 𝒜 fun k w hw ↦ by
        rw [LinearMap.comp_apply, LinearMap.zero_apply, rightMul_apply_of_mem 𝒜 mul hb hw,
          map_units_smul_rep, rightMul_apply_of_mem 𝒜 mul ha (by simpa using hmul hw hb),
          h0, smul_zero, smul_zero],
    split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [LinearMap.add_comp, h1, h2])
      (fun _ _ _ h1 h2 ↦ by simp [LinearMap.comp_add, h1, h2])
      fun i j a b ha hb ↦ linearMap_ext_of_mem 𝒜 fun k w hw ↦ by
        rw [LinearMap.comp_apply, LinearMap.zero_apply,
          rightMul_apply_of_mem 𝒜 mul ha (by simpa using hmul hb hw), h0, smul_zero]⟩

/-- **Remark (L1289):** Every pseudo-Euclidean Novikov superalgebra `(A, •, B)` is a left-Leibniz
`L`-superalgebra, so `(R•, L•)` defines a representation of `A` on `A`. -/
theorem isLeftLeibnizLSuperRep_adjoint_of_isPseudoEuclideanNovikovSuper [CharZero K]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    IsLeftLeibnizLSuperRep 𝒜 𝒜 mul (rightMul 𝒜 mul) mul :=
  let ⟨hL, hLs⟩ := isLeftLeibniz_and_isL_of_isPseudoEuclideanNovikovSuper hPN
  isLeftLeibnizLSuperRep_adjoint 𝒜 hL hLs

end Representations

/-! ### Even pseudo-Euclidean Novikov superalgebras via `B ⊕ V` (Remark L1294) -/

section EvenOddDecomposition

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]

/-- Restriction of an even superalgebra product `mul` to the even part `𝒜 0`. -/
def evenPartMul {mul : A →ₗ[K] A →ₗ[K] A} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) :
    ↥(𝒜 0) →ₗ[K] ↥(𝒜 0) →ₗ[K] ↥(𝒜 0) :=
  LinearMap.mk₂ K (fun u v ↦ ⟨mul u.1 v.1, by simpa using hmul u.2 v.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

/-- Induced left action of `𝒜 0` on `𝒜 1`: `l(u)(x) = u • x`. -/
def evenPartLeftAction {mul : A →ₗ[K] A →ₗ[K] A} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) :
    ↥(𝒜 0) →ₗ[K] ↥(𝒜 1) →ₗ[K] ↥(𝒜 1) :=
  LinearMap.mk₂ K (fun u x ↦ ⟨mul u.1 x.1, by simpa using hmul u.2 x.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

/-- Induced right action of `𝒜 0` on `𝒜 1`: `r(u)(x) = R•_u(x) = x • u`. -/
def evenPartRightAction {mul : A →ₗ[K] A →ₗ[K] A} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) :
    ↥(𝒜 0) →ₗ[K] ↥(𝒜 1) →ₗ[K] ↥(𝒜 1) :=
  LinearMap.mk₂ K (fun u x ↦ ⟨mul x.1 u.1, by simpa using hmul x.2 u.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

private lemma isHomogeneousAction_purelyEven {K' M N : Type*} [Field K'] [AddCommGroup M]
    [Module K' M] [AddCommGroup N] [Module K' N] (φ : M →ₗ[K'] N →ₗ[K'] N) :
    IsHomogeneousAction (purelyEvenGrading K' M) (purelyEvenGrading K' N) 0 φ :=
  isHomogeneousAction_iff.mpr
    (purelyEven_rel (fun _ _ ↦ trivial) (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp))

/-- **Remark (L1294, forward direction (i)–(iv)):** For an even pseudo-Euclidean Novikov
superalgebra `(A, •, B)`, the even part `(A₀, •, B|_{A₀})` is a pseudo-Euclidean Novikov algebra,
`(A₁, B|_{A₁})` is a symplectic vector space, `(r, l)` is a representation of `A₀` on `A₁` with
`B|_{A₁}`-antisymmetric `l(u)`, and `B(x • y, u) = B(y, x • u) = B(y, r(u)(x))`. -/
theorem even_pseudoEuclideanNovikovSuper_decomposition [CharZero K]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) :
    have hmul : IsHomogeneousBilinearMap 𝒜 0 mul :=
      ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp
        ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).2.1).1).1
    IsPseudoEuclideanNovikovSuper (purelyEvenGrading K ↥(𝒜 0)) 0
        (B.restrict (𝒜 0)) (evenPartMul 𝒜 hmul) ∧
      ((B.restrict (𝒜 1)).IsAlt ∧ (B.restrict (𝒜 1)).Nondegenerate) ∧
      (IsLeftLeibnizLSuperRep (purelyEvenGrading K ↥(𝒜 0)) (purelyEvenGrading K ↥(𝒜 1))
          (evenPartMul 𝒜 hmul) (evenPartRightAction 𝒜 hmul) (evenPartLeftAction 𝒜 hmul) ∧
        ∀ (u : 𝒜 0) (x y : 𝒜 1),
          B (evenPartLeftAction 𝒜 hmul u x).1 y.1 = -(B x.1 (evenPartLeftAction 𝒜 hmul u y).1)) ∧
      (∀ (x y : 𝒜 1) (u : 𝒜 0),
        B (mul x.1 y.1) u.1 = B y.1 (mul x.1 u.1) ∧
          B y.1 (mul x.1 u.1) = B y.1 (evenPartRightAction 𝒜 hmul u x).1) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  obtain ⟨hHom, hSy, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  obtain ⟨hLS, hR⟩ := (isNovikovSuper_iff 𝒜).mp hNov
  obtain ⟨hmul, hLS2⟩ := (isLeftSymmSuper_iff 𝒜).mp hLS
  have hR2 := ((isRSuper_iff 𝒜).mp hR).2
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  have hSy2 := isSuperSymmForm_iff.mp hSy
  have hHom2 := isHomogeneousForm_iff.mp hHom
  have ⟨hL, hLs⟩ := isLeftLeibniz_and_isL_of_isPseudoEuclideanNovikovSuper hPN
  have h0 := mul_mul_eq_zero_of_isLeftLeibniz_isL hL hLs
  have hndPart : ∀ i : ZMod 2, (B.restrict (𝒜 i)).Nondegenerate := fun i ↦ by
    have hsum : ∀ y : A, proj 𝒜 i y + proj 𝒜 (i + 1) y = y := fun y ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · simp
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]; exact proj_zero_add_proj_one 𝒜 y
    refine ⟨fun x hx ↦ Subtype.ext (hnd.1 x.1 fun y ↦ ?_),
      fun x hx ↦ Subtype.ext (hnd.2 x.1 fun y ↦ ?_)⟩
    · rw [← hsum y, map_add, hHom2 _ _ _ _ x.2 (proj_mem 𝒜 (i + 1) y) (zmod2_add_ne_zero i),
        add_zero]; exact hx ⟨proj 𝒜 i y, proj_mem 𝒜 i y⟩
    · rw [← hsum y, map_add, LinearMap.add_apply,
        hHom2 _ _ _ _ (proj_mem 𝒜 (i + 1) y) x.2 (zmod2_add_ne_zero' i), add_zero]
      exact hx ⟨proj 𝒜 i y, proj_mem 𝒜 i y⟩
  have halt1 : (B.restrict (𝒜 1)).IsAlt := fun x ↦
    eq_zero_of_eq_neg_rep (by simpa [koszulSign_one_one] using hSy2 1 1 x.1 x.1 x.2 x.2)
  have hpart1 : IsPseudoEuclideanNovikovSuper (purelyEvenGrading K ↥(𝒜 0)) 0
      (B.restrict (𝒜 0)) (evenPartMul 𝒜 hmul) := by
    rw [isPseudoEuclideanNovikovSuper_iff, isPseudoEuclideanSuperspace_iff, isHomogeneousForm_iff,
      isSuperSymmForm_iff, isNovikovSuper_iff, isLeftSymmSuper_iff, isRSuper_iff, isLeftMulSkew_iff]
    refine ⟨⟨purelyEven_rel (fun _ _ h ↦ absurd rfl h) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun _ ↦ by simp),
      purelyEven_rel (fun x y ↦ by simpa using hSy2 0 0 x.1 y.1 x.2 y.2) (fun _ ↦ by simp)
        (fun _ ↦ by simp) (by simp), hndPart 0⟩,
      ⟨⟨isHomogeneousBilinearMap_zero_purelyEvenGrading _,
        purelyEven_rel (fun u v w ↦ Subtype.ext (by
            simpa [evenPartMul, LinearMap.mulAssociator_apply] using hLS2 0 0 u.1 v.1 u.2 v.2 w.1))
          (fun _ _ ↦ by simp [LinearMap.mulAssociator_apply])
          (fun _ _ ↦ by simp [LinearMap.mulAssociator_apply])
          (fun _ ↦ by simp [LinearMap.mulAssociator_apply])⟩,
        ⟨isHomogeneousBilinearMap_zero_purelyEvenGrading _,
          purelyEven_rel (fun u v w ↦ Subtype.ext (by
              simpa [evenPartMul] using hR2 0 0 u.1 v.1 u.2 v.2 w.1))
            (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp)⟩⟩,
      purelyEven_rel (fun u v w ↦ by simpa [evenPartMul] using hSk 0 0 u.1 v.1 u.2 v.2 w.1)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp)⟩
  have hpart3 : IsLeftLeibnizLSuperRep (purelyEvenGrading K ↥(𝒜 0)) (purelyEvenGrading K ↥(𝒜 1))
      (evenPartMul 𝒜 hmul) (evenPartRightAction 𝒜 hmul) (evenPartLeftAction 𝒜 hmul) := by
    have ⟨hL0, hLs0⟩ := isLeftLeibniz_and_isL_of_isPseudoEuclideanNovikovSuper hpart1
    rw [isLeftLeibnizLSuperRep_iff _ _ hL0 hLs0 (isHomogeneousAction_purelyEven _)
      (isHomogeneousAction_purelyEven _)]
    refine ⟨fun i j u v hu hv ↦ ?_,
      fun u v ↦ LinearMap.ext fun x ↦ Subtype.ext (by
        simpa [evenPartLeftAction, evenPartRightAction, evenPartMul] using
          ((isLSuper_iff 𝒜).mp hLs).2 0 1 u.1 x.1 u.2 x.2 v.1),
      fun u v ↦ LinearMap.ext fun x ↦ Subtype.ext (h0 u.1 v.1 x.1),
      fun u v ↦ LinearMap.ext fun x ↦ Subtype.ext (h0 x.1 v.1 u.1),
      fun u v ↦ LinearMap.ext fun x ↦ Subtype.ext (h0 v.1 x.1 u.1)⟩
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact LinearMap.ext fun x ↦ Subtype.ext (by
        simpa [supercommutator_linearMap_apply, evenPartLeftAction, sub_eq_zero] using
          ((isLSuper_iff 𝒜).mp hLs).2 0 0 u.1 v.1 u.2 v.2 x.1)
    · rw [(mem_purelyEvenGrading_one_iff K _).mp hv]; simp
    · rw [(mem_purelyEvenGrading_one_iff K _).mp hu]; simp
    · rw [(mem_purelyEvenGrading_one_iff K _).mp hu]; simp
  exact ⟨hpart1, ⟨halt1, hndPart 1⟩, ⟨hpart3, fun u x y ↦ by
    simpa [evenPartLeftAction] using hSk 0 1 u.1 x.1 u.2 x.2 y.1⟩,
    fun x y u ↦ ⟨by simpa [koszulSign_one_one] using hSk 1 1 x.1 y.1 x.2 y.2 u.1, rfl⟩⟩

end EvenOddDecomposition

section EvenOddReconstruction

variable {K B V : Type*} [Field K] [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V]

/-- The bilinear product `x ∘ y ∈ B` defined by `⟨x ∘ y, u⟩_B = ⟨y, r(u)(x)⟩_V` in Remark L1294. -/
noncomputable def evenOddCirc [FiniteDimensional K B] {formB : LinearMap.BilinForm K B}
    (hPEB : IsPseudoEuclideanSuperspace (purelyEvenGrading K B) 0 formB)
    (formV : LinearMap.BilinForm K V) (r : B →ₗ[K] V →ₗ[K] V) : V →ₗ[K] V →ₗ[K] B :=
  LinearMap.mk₂ K (fun x y ↦ hPEB.toDualEquiv.symm (LinearMap.comp (formV y) (r.flip x)))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)

/-- Defining pairing identity `⟨x ∘ y, u⟩_B = ⟨y, r(u)(x)⟩_V` for `evenOddCirc`. -/
@[simp] theorem evenOddCirc_spec [FiniteDimensional K B] {formB : LinearMap.BilinForm K B}
    (hPEB : IsPseudoEuclideanSuperspace (purelyEvenGrading K B) 0 formB)
    (formV : LinearMap.BilinForm K V) (r : B →ₗ[K] V →ₗ[K] V) (x y : V) (u : B) :
    formB (evenOddCirc hPEB formV r x y) u = formV y (r u x) := hPEB.apply_toDualEquiv_symm _ u

/-- Product on `B ⊕ V` in the converse construction of Remark L1294:
`(u + x) • (v + y) = (u •_B v + x ∘ y) + (l(u)(y) + r(v)(x))`. -/
def evenOddExtensionMul (mulB : B →ₗ[K] B →ₗ[K] B) (r l : B →ₗ[K] V →ₗ[K] V)
    (circ : V →ₗ[K] V →ₗ[K] B) : (B × V) →ₗ[K] (B × V) →ₗ[K] (B × V) :=
  LinearMap.mk₂ K (fun p q ↦ (mulB p.1 q.1 + circ p.2 q.2, l p.1 q.2 + r q.1 p.2))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]))

/-- Even bilinear form `⟨u + x, v + y⟩ = ⟨u, v⟩_B + ⟨x, y⟩_V` on `B ⊕ V` (Remark L1294). -/
def evenOddExtensionForm (formB : LinearMap.BilinForm K B) (formV : LinearMap.BilinForm K V) :
    LinearMap.BilinForm K (B × V) :=
  LinearMap.mk₂ K (fun p q ↦ formB p.1 q.1 + formV p.2 q.2)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [mul_add])

/-- **Remark (L1294, converse direction):** Given a finite-dimensional pseudo-Euclidean Novikov
algebra `(B, •_B, ⟨·,·⟩_B)`, a symplectic vector space `(V, ⟨·,·⟩_V)`, and a representation `(r, l)`
of `B` on `V` with `⟨·,·⟩_V`-antisymmetric `l(u)` satisfying the four compatibility conditions,
`B ⊕ V` is an even pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_evenOddExtension [CharZero K] [FiniteDimensional K B]
    {formB : LinearMap.BilinForm K B} {mulB : B →ₗ[K] B →ₗ[K] B}
    (hPNB : IsPseudoEuclideanNovikovSuper (purelyEvenGrading K B) 0 formB mulB)
    {formV : LinearMap.BilinForm K V} (hValt : formV.IsAlt) (hVnd : formV.Nondegenerate)
    {r l : B →ₗ[K] V →ₗ[K] V}
    (hrep : IsLeftLeibnizLSuperRep (purelyEvenGrading K B) (purelyEvenGrading K V) mulB r l)
    (hlSkew : ∀ (u : B) (x y : V), formV (l u x) y = -(formV x (l u y)))
    (hc1 : ∀ x y z t : V,
      formB (evenOddCirc ((isPseudoEuclideanNovikovSuper_iff _).mp hPNB).1 formV r x t)
          (evenOddCirc ((isPseudoEuclideanNovikovSuper_iff _).mp hPNB).1 formV r y z) =
        -(formB (evenOddCirc ((isPseudoEuclideanNovikovSuper_iff _).mp hPNB).1 formV r y t)
          (evenOddCirc ((isPseudoEuclideanNovikovSuper_iff _).mp hPNB).1 formV r x z)))
    (hc2 : ∀ (u v : B) (x y : V), formV (r u x) (r v y) = -(formV (r u y) (r v x)))
    (hc3 : ∀ x y : V,
      l (evenOddCirc ((isPseudoEuclideanNovikovSuper_iff _).mp hPNB).1 formV r x y) = 0)
    (hc4 : ∀ (x y : V) (u : B),
      mulB (evenOddCirc ((isPseudoEuclideanNovikovSuper_iff _).mp hPNB).1 formV r x y) u = 0) :
    IsPseudoEuclideanNovikovSuper (prodGrading K B V) 0
      (evenOddExtensionForm formB formV)
      (evenOddExtensionMul mulB r l
        (evenOddCirc ((isPseudoEuclideanNovikovSuper_iff _).mp hPNB).1 formV r)) := by
  obtain ⟨hPEB, _, hSkewB⟩ := (isPseudoEuclideanNovikovSuper_iff _).mp hPNB
  obtain ⟨_, hSyB, hndB⟩ := isPseudoEuclideanSuperspace_iff.mp hPEB
  set circ := evenOddCirc hPEB formV r
  set form := evenOddExtensionForm formB formV
  set mul := evenOddExtensionMul mulB r l circ
  have hBsym : ∀ u v : B, formB v u = formB u v := fun u v ↦ by
    simpa using (isSuperSymmForm_iff.mp hSyB) 0 0 u v trivial trivial
  have hVskew : ∀ x y : V, formV y x = -(formV x y) := fun x y ↦
    (LinearMap.BilinForm.IsAlt.neg_eq hValt x y).symm
  have ⟨hLB, hLsB⟩ := isLeftLeibniz_and_isL_of_isPseudoEuclideanNovikovSuper hPNB
  have hmulB0 := mul_mul_eq_zero_of_isLeftLeibniz_isL hLB hLsB
  have ⟨hll, hlr, hlm, hrr, hrl⟩ := (isLeftLeibnizLSuperRep_iff _ _ hLB hLsB
    (isHomogeneousAction_purelyEven r) (isHomogeneousAction_purelyEven l)).mp hrep
  have hPE : IsPseudoEuclideanSuperspace (prodGrading K B V) 0 form := by
    rw [isPseudoEuclideanSuperspace_iff, isHomogeneousForm_iff, isSuperSymmForm_iff]
    refine ⟨fun i j p q hp hq hij ↦ ?_, fun i j p q hp hq ↦ ?_, ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
    · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · exact absurd rfl hij
      · simp [form, evenOddExtensionForm, (mem_prodGrading_zero_iff K B V).mp hp,
          (mem_prodGrading_one_iff K B V).mp hq]
      · simp [form, evenOddExtensionForm, (mem_prodGrading_one_iff K B V).mp hp,
          (mem_prodGrading_zero_iff K B V).mp hq]
      · exact absurd (by decide : (1 : ZMod 2) + 1 = 0) hij
    · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp only [form, evenOddExtensionForm, LinearMap.mk₂_apply,
          (mem_prodGrading_zero_iff K B V).mp hp, (mem_prodGrading_zero_iff K B V).mp hq,
          map_zero, add_zero, koszulSign_zero_left, one_smul, hBsym]
      · simp [form, evenOddExtensionForm, (mem_prodGrading_zero_iff K B V).mp hp,
          (mem_prodGrading_one_iff K B V).mp hq]
      · simp [form, evenOddExtensionForm, (mem_prodGrading_one_iff K B V).mp hp,
          (mem_prodGrading_zero_iff K B V).mp hq]
      · simp only [form, evenOddExtensionForm, LinearMap.mk₂_apply,
          (mem_prodGrading_one_iff K B V).mp hp, (mem_prodGrading_one_iff K B V).mp hq,
          map_zero, zero_add, koszulSign_one_one, Units.neg_smul, one_smul]
        exact hVskew p.2 q.2
    · exact Prod.ext (hndB.1 p.1 fun v ↦ by simpa [form, evenOddExtensionForm] using hp (v, 0))
        (hVnd.1 p.2 fun y ↦ by simpa [form, evenOddExtensionForm] using hp (0, y))
    · exact Prod.ext (hndB.2 p.1 fun v ↦ by simpa [form, evenOddExtensionForm] using hp (v, 0))
        (hVnd.2 p.2 fun y ↦ by simpa [form, evenOddExtensionForm] using hp (0, y))
  have hmul_even : IsHomogeneousBilinearMap (prodGrading K B V) 0 mul := fun i j p q hp hq ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hp hq <;>
      simp [mul, evenOddExtensionMul, hp, hq, show (1 : ZMod 2) + 1 + 0 = 0 by decide]
  have hcirc_rl : ∀ u x y, circ (l u x) y = 0 := fun u x y ↦ hndB.1 _ fun v ↦ by
    rw [evenOddCirc_spec, show r v (l u x) = 0 from LinearMap.congr_fun (hrl v u) x, map_zero]
  have hcirc_rr : ∀ u x y, circ (r u x) y = 0 := fun u x y ↦ hndB.1 _ fun v ↦ by
    rw [evenOddCirc_spec, show r v (r u x) = 0 from LinearMap.congr_fun (hrr v u) x, map_zero]
  have hcirc_l : ∀ u x y, mulB u (circ x y) = circ x (l u y) := fun u x y ↦
    sub_eq_zero.mp (hndB.1 _ fun v ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      have hsk : formB (mulB u (circ x y)) v = -(formB (circ x y) (mulB u v)) := by
        simpa using ((isLeftMulSkew_iff _).mp hSkewB) 0 0 u (circ x y) trivial trivial v
      rw [hsk, evenOddCirc_spec, evenOddCirc_spec, ← LinearMap.congr_fun (hlr u v) x,
        LinearMap.comp_apply, hlSkew u y (r v x)])
  have hcirc_r : ∀ u x y, circ x (r u y) = -(circ y (r u x)) := fun u x y ↦
    sub_eq_zero.mp (hndB.1 _ fun v ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, evenOddCirc_spec, map_neg,
        LinearMap.neg_apply, evenOddCirc_spec, hc2 u v y x])
  have hr_circ : ∀ x y z, r (circ y z) x = -(r (circ x z) y) := fun x y z ↦
    sub_eq_zero.mp (hVnd.2 _ fun t ↦ by
      rw [map_sub, sub_eq_zero, map_neg, ← evenOddCirc_spec hPEB formV r x t (circ y z),
        ← evenOddCirc_spec hPEB formV r y t (circ x z), hc1 x y z t])
  have hLrep : IsLSuper (prodGrading K B V) mul := (isLSuper_iff _).mpr
    ⟨hmul_even, fun i j p q hp hq ↦
      split_hom (prodGrading K B V) (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun k t ht ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;>
          simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hp hq ht <;>
          refine Prod.ext ?_ ?_ <;>
          simp only [mul, evenOddExtensionMul, LinearMap.mk₂_apply, hp, hq, ht, map_zero,
            LinearMap.zero_apply, zero_add, add_zero, koszulSign_zero_left, koszulSign_zero_right,
            koszulSign_one_one, one_smul, Units.neg_smul, Prod.fst_neg, Prod.snd_neg, neg_zero]
        · simpa using ((isLSuper_iff _).mp hLsB).2 0 0 p.1 q.1 trivial trivial t.1
        · have h := LinearMap.congr_fun (hll (i := 0) (j := 0) (u := p.1) (v := q.1) trivial
            trivial) t.2
          rw [supercommutator_linearMap_apply, koszulSign_zero_left, one_smul,
            LinearMap.zero_apply] at h; exact sub_eq_zero.mp h
        · exact LinearMap.congr_fun (hlr p.1 t.1) q.2
        · exact hcirc_l p.1 q.2 t.2
        · exact (LinearMap.congr_fun (hlr q.1 t.1) p.2).symm
        · exact (hcirc_l q.1 p.2 t.2).symm
        · exact hcirc_r t.1 p.2 q.2
        · exact hr_circ p.2 q.2 t.2⟩
  have hLeib : IsLeftLeibnizSuper (prodGrading K B V) mul := (isLeftLeibnizSuper_iff _).mpr
    ⟨hmul_even, fun i j p q hp hq s ↦ by
      rw [((isLSuper_iff _).mp hLrep).2 i j p q hp hq s, sub_self]
      refine Prod.ext (by simp [mul, evenOddExtensionMul, hmulB0, hc4, hcirc_rl, hcirc_rr]) ?_
      simp only [mul, evenOddExtensionMul, LinearMap.mk₂_apply, map_add, LinearMap.add_apply,
        hlm, hc3, LinearMap.zero_apply, Prod.snd_zero, zero_add]
      rw [show r s.1 (l p.1 q.2) = 0 from LinearMap.congr_fun (hrl s.1 p.1) q.2,
        show r s.1 (r q.1 p.2) = 0 from LinearMap.congr_fun (hrr s.1 q.1) p.2, add_zero]⟩
  have hSkew : IsLeftMulSkew (prodGrading K B V) form mul := (isLeftMulSkew_iff _).mpr
    fun i j p q hp hq ↦ split_hom (prodGrading K B V)
      (fun _ _ h1 h2 ↦ by simp only [map_add, smul_add, neg_add, h1, h2]) fun k t ht ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;>
          simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hp hq ht <;>
          simp only [form, mul, evenOddExtensionForm, evenOddExtensionMul, LinearMap.mk₂_apply,
            hp, hq, ht, map_zero, LinearMap.zero_apply, zero_add, add_zero, koszulSign_zero_left,
            koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, neg_zero, neg_neg]
        · simpa using ((isLeftMulSkew_iff _).mp hSkewB) 0 0 p.1 q.1 trivial trivial t.1
        · exact hlSkew p.1 q.2 t.2
        · rw [hBsym, evenOddCirc_spec, hVskew]
        · exact evenOddCirc_spec hPEB formV r p.2 q.2 t.1
  exact (isPseudoEuclideanNovikovSuper_iff _).mpr
    ⟨hPE, isNovikovSuper_of_isLeftLeibniz_isL hLeib hLrep, hSkew⟩

end EvenOddReconstruction

/-! ### Associated product `⋆`, Proposition `Pr associe`, and 2-step nilpotent Lie superalgebras -/

section AssociatedProduct

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- `star` is the associated product of `(A, mul, B)` (Eq. `\eqref{produce associe}`) if
`B (mul u v) w = B u (star v w)` for all `u, v, w ∈ A`. -/
def IsAssociatedProd (B : LinearMap.BilinForm K A) (mul star : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∀ u v w : A, B (mul u v) w = B u (star v w)

theorem isAssociatedProd_def (B : LinearMap.BilinForm K A) (mul star : A →ₗ[K] A →ₗ[K] A) :
    IsAssociatedProd B mul star = (∀ u v w : A, B (mul u v) w = B u (star v w)) := by rfl

@[simp] theorem isAssociatedProd_iff {B : LinearMap.BilinForm K A} {mul star : A →ₗ[K] A →ₗ[K] A} :
    IsAssociatedProd B mul star ↔ ∀ u v w : A, B (mul u v) w = B u (star v w) := Iff.rfl

/-- Uniqueness of the associated product for a non-degenerate bilinear form. -/
theorem IsAssociatedProd.unique {B : LinearMap.BilinForm K A} (hnd : B.Nondegenerate)
    {mul s₁ s₂ : A →ₗ[K] A →ₗ[K] A}
    (h₁ : IsAssociatedProd B mul s₁) (h₂ : IsAssociatedProd B mul s₂) : s₁ = s₂ :=
  LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ sub_eq_zero.mp (hnd.2 (s₁ v w - s₂ v w) fun u ↦ by
    rw [map_sub, ← h₁ u v w, ← h₂ u v w, sub_self])

/-- On a finite-dimensional pseudo-Euclidean superspace, canonical construction of the associated
product `⋆` satisfying `B (u • v) w = B u (v ⋆ w)`. -/
noncomputable def associatedProd [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A}
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    (mul : A →ₗ[K] A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  let toDualR : A ≃ₗ[K] Module.Dual K A :=
    LinearEquiv.ofBijective B.flip
      (LinearMap.BilinForm.isPerfPair_iff_nondegenerate.mpr
        (isPseudoEuclideanSuperspace_iff.mp hPE).2.2).bijective_right
  LinearMap.mk₂ K (fun v w ↦ toDualR.symm (LinearMap.comp (B.flip w) (mul.flip v)))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)

/-- `associatedProd hPE mul` satisfies the defining identity `B (u • v) w = B u (v ⋆ w)`. -/
theorem isAssociatedProd_associatedProd [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A}
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    (mul : A →ₗ[K] A →ₗ[K] A) : IsAssociatedProd B mul (associatedProd hPE mul) := fun u v w ↦ by
  let toDualR : A ≃ₗ[K] Module.Dual K A :=
    LinearEquiv.ofBijective B.flip
      (LinearMap.BilinForm.isPerfPair_iff_nondegenerate.mpr
        (isPseudoEuclideanSuperspace_iff.mp hPE).2.2).bijective_right
  exact (LinearMap.congr_fun
    (toDualR.apply_symm_apply (LinearMap.comp (B.flip w) (mul.flip v))) u).symm

/-- For any even product `mul` and homogeneous non-degenerate form `B` of parity `p`, the
associated product `⋆` is an even bilinear map. -/
theorem IsAssociatedProd.isHomogeneousBilinearMap_zero {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) {mul star : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) (hstar : IsAssociatedProd B mul star) :
    IsHomogeneousBilinearMap 𝒜 0 star := by
  obtain ⟨hHom, _, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  intro j k v w hv hw
  rw [add_zero, mem_iff_proj_eq_self 𝒜]
  refine sub_eq_zero.mp (hnd.2 _ (split_hom 𝒜 (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun i a ha ↦ ?_))
  rw [map_sub, sub_eq_zero]
  by_cases h : i + (j + k) = p
  · rw [hHom.apply_right_eq_proj ha (star v w),
      show i + p = j + k from (fun i j k p : ZMod 2 ↦ by revert i j k p; decide :
        ∀ i j k p : ZMod 2, i + (j + k) = p → i + p = j + k) i j k p h]
  · rw [(isHomogeneousForm_iff.mp hHom) _ _ _ _ ha (proj_mem 𝒜 (j + k) _) h, ← hstar a v w]
    exact ((isHomogeneousForm_iff.mp hHom) _ _ _ _ (by simpa using hmul ha hv) hw
      (by simpa [add_assoc] using h)).symm

/-- **Proposition `\ref{Pr associe}`(a):** `u ⋆ v = -(-1)^(|u||v|) v ⋆ u` (super-skew-symmetry). -/
theorem IsAssociatedProd.isSuperSkewBilin {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) {mul star : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) (hskew : IsLeftMulSkew 𝒜 B mul)
    (hstar : IsAssociatedProd B mul star) : IsSuperSkewBilin 𝒜 star := by
  obtain ⟨_, hSy, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  intro j k v w hv hw
  refine sub_eq_zero.mp (hnd.2 _ (split_hom 𝒜
    (fun _ _ h1 h2 ↦ by rw [map_add, LinearMap.add_apply, h1, h2, add_zero]) fun i a ha ↦ ?_))
  rw [sub_neg_eq_add, map_add, map_units_smul_rep, ← hstar a v w, ← hstar a w v,
    ((isLeftMulSkew_iff 𝒜).mp hskew) _ _ _ _ ha hv w,
    (isSuperSymmForm_iff.mp hSy) _ _ _ _ (by simpa using hmul ha hw) hv, smul_smul,
    ks_skew, neg_add_cancel]

/-- **Proposition `\ref{Pr associe}`(b):** For a pseudo-Euclidean left-symmetric superalgebra,
`(u • v) ⋆ w - u ⋆ (v ⋆ w) = u • (v ⋆ w) - (-1)^(|u||v|) v ⋆ (u • w)`. -/
theorem IsAssociatedProd.leftSymm_identity {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) {mul star : A →ₗ[K] A →ₗ[K] A}
    (hLS : IsLeftSymmSuper 𝒜 mul) (hskew : IsLeftMulSkew 𝒜 B mul)
    (hstar : IsAssociatedProd B mul star) {j k : ZMod 2} {v w : A} (hv : v ∈ 𝒜 j)
    (hw : w ∈ 𝒜 k) (z : A) :
    star (mul v w) z - star v (star w z) =
      mul v (star w z) - koszulSign j k • star w (mul v z) := by
  obtain ⟨_, _, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  obtain ⟨hmul, hLS2⟩ := (isLeftSymmSuper_iff 𝒜).mp hLS
  have hSk := (isLeftMulSkew_iff 𝒜).mp hskew
  refine sub_eq_zero.mp (hnd.2 _ (split_hom 𝒜 (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun i a ha ↦ ?_))
  have hass := congrArg (fun x ↦ B x z) (hLS2 i j a v ha hv w)
  simp only [LinearMap.mulAssociator_apply, map_sub, LinearMap.sub_apply,
    map_units_smul_rep, units_smul_lm_apply] at hass
  have ht1 : B (mul (mul a v) w) z = B a (star v (star w z)) := by
    rw [hstar (mul a v) w z, hstar a v (star w z)]
  have ht3 : koszulSign i j • B (mul (mul v a) w) z = -(B a (mul v (star w z))) := by
    rw [hstar (mul v a) w z, hSk j i v a hv ha (star w z), smul_neg, smul_smul,
      koszulSign_comm j i, koszulSign_mul_self, one_smul]
  have ht4 : koszulSign i j • B (mul v (mul a w)) z =
      -(koszulSign j k • B a (star w (mul v z))) := by
    rw [hSk j (i + k) v (mul a w) hv (by simpa using hmul ha hw) z, hstar a w (mul v z),
      smul_neg, smul_smul, ks_rep3]
  rw [ht1, hstar a (mul v w) z, smul_sub, ht3, ht4] at hass
  simp only [map_sub, map_units_smul_rep]; linear_combination -hass

/-- **Proposition `\ref{Pr associe}`(c):** For a pseudo-Euclidean Novikov superalgebra,
`u ⋆ (v ⋆ w) = 0` for all `u, v, w ∈ A`. -/
theorem IsAssociatedProd.star_star_eq_zero [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul star : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hstar : IsAssociatedProd B mul star) (u v w : A) : star u (star v w) = 0 :=
  (isPseudoEuclideanSuperspace_iff.mp
    ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).1).2.2.2 _ fun a ↦ by
    rw [← hstar a u (star v w), ← hstar (mul a u) v w,
      mul_mul_eq_zero_of_isPseudoEuclideanNovikovSuper hPN a u v, map_zero, LinearMap.zero_apply]

/-- **Proposition `\ref{Pr associe}`(d):** For a pseudo-Euclidean Novikov superalgebra,
`u • (v ⋆ w) = 0` for all `u, v, w ∈ A`. -/
theorem IsAssociatedProd.mul_star_eq_zero [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul star : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hstar : IsAssociatedProd B mul star) (u v w : A) : mul u (star v w) = 0 := by
  obtain ⟨hPE, _, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  refine (isPseudoEuclideanSuperspace_iff.mp hPE).2.2.2 _ ?_; revert u
  exact split_hom₂ 𝒜 (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
    fun i j x y hx hy ↦ by
      have h := ((isLeftMulSkew_iff 𝒜).mp hSkew) i j x y hx hy (star v w)
      rw [← hstar (mul x y) v w, mul_mul_eq_zero_of_isPseudoEuclideanNovikovSuper hPN,
        map_zero, LinearMap.zero_apply] at h
      exact (units_smul_eq_zero_iff_rep _).mp (neg_eq_zero.mp h.symm)

/-- **Proposition `\ref{Pr associe}`(e):** For a pseudo-Euclidean Novikov superalgebra,
`(u • v) ⋆ w = -(-1)^(|u||v|) v ⋆ (u • w)` for all homogeneous `u, v ∈ A` and `w ∈ A`. -/
theorem IsAssociatedProd.mul_star_comm [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul star : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hstar : IsAssociatedProd B mul star) {i j : ZMod 2} {u v : A} (hu : u ∈ 𝒜 i)
    (hv : v ∈ 𝒜 j) (w : A) :
    star (mul u v) w = -(koszulSign i j • star v (mul u w)) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  have hb := hstar.leftSymm_identity hPE ((isNovikovSuper_iff 𝒜).mp hNov).1 hSkew hu hv w
  rw [hstar.star_star_eq_zero hPN u v w, hstar.mul_star_eq_zero hPN u v w, sub_zero, zero_sub] at hb
  exact hb

/-- **Proposition (L1417, forward direction):** For a pseudo-Euclidean Novikov superalgebra
`(A, •, B)`, the associated product `⋆` endows `(A, 𝒜)` with a Lie superalgebra structure. -/
@[instance_reducible]
def associatedLieSuperalgebra [CharZero K] (𝒜 : ZMod 2 → Submodule K A)
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul star : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hstar : IsAssociatedProd B mul star) : LieSuperalgebra K 𝒜 where
  bracket := star
  bracket_mem_grading := fun _ _ _ _ hx hy ↦ by
    obtain ⟨hPE, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
    simpa using hstar.isHomogeneousBilinearMap_zero hPE
      ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1 hx hy
  bracket_skew := fun _ _ _ _ hx hy ↦ by
    obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
    exact hstar.isSuperSkewBilin hPE
      ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1 hSkew hx hy
  bracket_jacobi := fun {i j x y} z hx hy ↦ by
    obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
    have hmul := ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1
    have h0 := hstar.star_star_eq_zero hPN
    have hxy : star x y ∈ 𝒜 (i + j) := by
      simpa using hstar.isHomogeneousBilinearMap_zero hPE hmul hx hy
    have hleft : ∀ w, star (star x y) w = 0 := split_hom 𝒜 (fun _ _ h1 h2 ↦ by simp [h1, h2])
      fun _ c hc ↦ by rw [hstar.isSuperSkewBilin hPE hmul hSkew hxy hc, h0, smul_zero, neg_zero]
    rw [h0, h0, hleft z, smul_zero, add_zero]

/-- **Proposition (L1417, forward direction):** The associated Lie superalgebra `(A, ⋆)` of a
pseudo-Euclidean Novikov superalgebra is `2`-step nilpotent. -/
theorem isTwoStepNilpotentLieSuper_associated [CharZero K] (𝒜 : ZMod 2 → Submodule K A)
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul star : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hstar : IsAssociatedProd B mul star) :
    let _ := associatedLieSuperalgebra 𝒜 hPN hstar
    IsTwoStepNilpotentLieSuper 𝒜 := by
  let _ := associatedLieSuperalgebra 𝒜 hPN hstar
  exact (isTwoStepNilpotentLieSuper_iff (ℒ := 𝒜)).mpr (hstar.star_star_eq_zero hPN)

/-- Canonical product `•` defined from a Lie bracket `⋆` via `B (u • v) w = B u (v ⋆ w)`
on a finite-dimensional pseudo-Euclidean superspace (Proposition L1417, converse). -/
noncomputable def productOfLieBracket [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A}
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    (bracket : A →ₗ[K] A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K (fun u v ↦ hPE.toDualEquiv.symm (LinearMap.comp (B u) (bracket v)))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)

/-- Defining pairing identity `B (u • v) w = B u (v ⋆ w)` for `productOfLieBracket`. -/
theorem isAssociatedProd_productOfLieBracket [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A}
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    (bracket : A →ₗ[K] A →ₗ[K] A) :
    IsAssociatedProd B (productOfLieBracket hPE bracket) bracket := fun u v w ↦
  hPE.apply_toDualEquiv_symm (LinearMap.comp (B u) (bracket v)) w

/-- **Proposition (L1417, converse direction):** Let `(g, ⋆)` be a `2`-step nilpotent Lie
superalgebra endowed with a pseudo-Euclidean form `B` of parity `p`, and let `•` satisfy
`B (u • v) w = B u (v ⋆ w)` and identity (e) of Proposition `\ref{Pr associe}`. Then
`(g, •, B)` is a pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_of_twoStepNilpotentLieSuper {𝒢 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒢] [LieSuperalgebra K 𝒢] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (h2step : IsTwoStepNilpotentLieSuper 𝒢)
    (hPE : IsPseudoEuclideanSuperspace 𝒢 p B) {mul : A →ₗ[K] A →ₗ[K] A}
    (hrel : IsAssociatedProd B mul (LieSuperalgebra.bracket 𝒢))
    (he : ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒢 i → v ∈ 𝒢 j → ∀ w : A,
      LieSuperalgebra.bracket 𝒢 (mul u v) w =
        -(koszulSign i j • LieSuperalgebra.bracket 𝒢 v (mul u w))) :
    IsPseudoEuclideanNovikovSuper 𝒢 p B mul := by
  obtain ⟨hHom, hSy, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have h2 := (isTwoStepNilpotentLieSuper_iff (ℒ := 𝒢)).mp h2step
  have hmul_even : IsHomogeneousBilinearMap 𝒢 0 mul := fun i j u v hu hv ↦ by
    rw [add_zero, mem_iff_proj_eq_self 𝒢]
    refine sub_eq_zero.mp (hnd.1 _ (split_hom 𝒢
      (fun _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero]) fun k c hc ↦ ?_))
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    by_cases h : (i + j) + k = p
    · rw [hHom.apply_left_eq_proj (mul u v) hc,
        show k + p = i + j from (fun i j k p : ZMod 2 ↦ by revert i j k p; decide :
          ∀ i j k p : ZMod 2, (i + j) + k = p → k + p = i + j) i j k p h]
    · rw [(isHomogeneousForm_iff.mp hHom) _ _ _ _ (proj_mem 𝒢 (i + j) _) hc h, hrel u v c]
      exact ((isHomogeneousForm_iff.mp hHom) _ _ _ _ hu (LieSuperalgebra.bracket_mem_grading hv hc)
        (by simpa [add_assoc] using h)).symm
  have hskew : IsLeftMulSkew 𝒢 B mul := (isLeftMulSkew_iff 𝒢).mpr fun i j u v hu hv ↦
    split_hom 𝒢 (fun _ _ h1 h2 ↦ by simp only [map_add, smul_add, neg_add, h1, h2]) fun k c hc ↦ by
      rw [hrel u v c, LieSuperalgebra.bracket_skew hv hc, map_neg, map_units_smul_rep,
        ← hrel u c v,
        (isSuperSymmForm_iff.mp hSy) _ _ _ _ hv (by simpa using hmul_even hu hc), smul_smul,
        (fun i j k : ZMod 2 ↦ by revert i j k; decide :
          ∀ i j k, koszulSign j k * koszulSign j (i + k) = koszulSign i j) i j k]
  have h0 : ∀ u v w : A, mul (mul u v) w = 0 := fun u v w ↦ hnd.1 _ fun z ↦ by
    rw [hrel (mul u v) w z, hrel u v (LieSuperalgebra.bracket 𝒢 w z), h2 v w z, map_zero]
  have hLs : IsLSuper 𝒢 mul := (isLSuper_iff 𝒢).mpr ⟨hmul_even, fun i j u v hu hv ↦
    split_hom 𝒢 (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun k c hc ↦
      sub_eq_zero.mp (hnd.1 _ fun z ↦ by
        rw [map_sub, LinearMap.sub_apply, map_units_smul_rep, units_smul_lm_apply, sub_eq_zero,
          hrel u (mul v c) z, he hv hc z, map_neg, map_units_smul_rep, ← hrel u c (mul v z),
          ((isLeftMulSkew_iff 𝒢).mp hskew) _ _ _ _ hv (by simpa using hmul_even hu hc) z,
          smul_neg, smul_smul, ks_rep3])⟩
  have hLeib : IsLeftLeibnizSuper 𝒢 mul := (isLeftLeibnizSuper_iff 𝒢).mpr
    ⟨hmul_even, fun i j u v hu hv w ↦ by rw [h0, ((isLSuper_iff 𝒢).mp hLs).2 i j u v hu hv w,
      sub_self]⟩
  exact (isPseudoEuclideanNovikovSuper_iff 𝒢).mpr
    ⟨hPE, isNovikovSuper_of_isLeftLeibniz_isL hLeib hLs, hskew⟩

/-- **Repaired Remark (L1447–1453):** For a pseudo-Euclidean superalgebra with left-multiplication
antisymmetry and associated product `⋆`, `⋆ = •` holds if and only if `(A, •)` is
super-anticommutative (`u • v = -(-1)^(|u||v|) v • u`). -/
theorem associatedProd_eq_mul_iff_isSuperSkewBilin {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) {mul star : A →ₗ[K] A →ₗ[K] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) (hskew : IsLeftMulSkew 𝒜 B mul)
    (hstar : IsAssociatedProd B mul star) :
    star = mul ↔ IsSuperSkewBilin 𝒜 mul := by
  obtain ⟨_, hSy, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  refine ⟨fun heq ↦ heq ▸ hstar.isSuperSkewBilin hPE hmul hskew, fun hanti ↦
    bilinearMap_ext_of_mem 𝒜 fun j k u hu v hv ↦ sub_eq_zero.mp (hnd.2 _ (split_hom 𝒜
      (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun i a ha ↦ ?_))⟩
  rw [map_sub, sub_eq_zero, ← hstar a u v,
    (isSuperSymmForm_iff.mp hSy) _ _ _ _ (by simpa using hmul hu hv) ha,
    ((isLeftMulSkew_iff 𝒜).mp hskew) _ _ _ _ hu hv a, hanti hu ha, map_neg, map_units_smul_rep,
    (isSuperSymmForm_iff.mp hSy) _ _ _ _ (by simpa using hmul ha hu) hv]
  simp only [smul_neg, neg_neg, smul_smul, ← mul_assoc, ks_anti, one_smul]

/-- Companion to Repaired Remark (L1447–1453): when `(A, •)` is super-anticommutative, the
supercommutator satisfies `[·, ·]_• = 2 • ⋆` (since `⋆ = •` and `[u, v]_• = 2(u • v)`). -/
theorem two_smul_associatedProd_eq_unnormSuperComm_of_isSuperSkewBilin
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    {mul star : A →ₗ[K] A →ₗ[K] A} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul)
    (hskew : IsLeftMulSkew 𝒜 B mul) (hstar : IsAssociatedProd B mul star)
    (hanti : IsSuperSkewBilin 𝒜 mul) :
    (2 : K) • star = unnormSuperComm 𝒜 mul := by
  have hst : star = mul := (associatedProd_eq_mul_iff_isSuperSkewBilin hPE hmul hskew hstar).mpr
    hanti
  refine bilinearMap_ext_of_mem 𝒜 fun i j u hu v hv ↦ ?_
  rw [hst, LinearMap.smul_apply, LinearMap.smul_apply, unnormSuperComm_apply_of_mem 𝒜 mul hu hv,
    hanti hv hu, smul_neg, sub_neg_eq_add, smul_smul, koszulSign_comm, koszulSign_mul_self,
    one_smul, two_smul]

end AssociatedProduct

end Papers.arxiv_2605_20775
