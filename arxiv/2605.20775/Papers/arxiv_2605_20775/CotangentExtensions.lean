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

public import Papers.arxiv_2605_20775.DualRepresentations

/-!
# Even and Odd Cotangent Extensions

Formalization of the cotangent extension constructions in Section 3.2 of Saïd Benayadi, Sofiane
Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties*
(`arXiv:2605.20775`):

- Even cotangent extension `T*(A) = A ⊕ A*` (`cotangentMul`, `cotangentForm`,
  `cotangentAssociatedProd`), Theorem `\ref{constriction}`, and Corollary `\ref{PP}`.
- Repaired purely even Example (requiring left-Leibniz `L`-algebras), parity-shifted dual action
  with the Manin parity-shift sign (`parityShiftDualAction`), Proposition `\ref{rep1-b}`, repaired
  Theorem `\ref{constriction1}`, and its Corollary.

## Source correspondence & errata

- `Main-New.tex` (`arXiv:2605.20775`), Section 3.2 (Theorem
  `\ref{constriction}` through Corollary after Theorem `\ref{constriction1}`).
- The Example preceding Proposition `\ref{rep1-b}` requires `(A, •)` to be a left-Leibniz
  `L`-algebra rather than an arbitrary Novikov algebra.
- Theorem `\ref{constriction1}` and its Corollary require the Manin parity-shift sign
  `(-1)^{|u|}` in `(φ*)^Π(u)(Π f) = (-1)^{|u|} Π(φ*(u)(f))`.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic helpers -/

private lemma map_units_smul_ce {F M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_lm_apply_ce {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (u : ℤˣ) (f : M →ₗ[K] N) (x : M) : (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_units_smul_ce {K : Type*} [CommRing K] (a : K) (u : ℤˣ) (b : K) :
    a * (u • b) = u • (a * b) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma val_units_smul_ps {M : Type*} [AddCommGroup M] (u : ℤˣ) (x : ParityShift M) :
    (u • x).val = u • x.val := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma split_hom_ce {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] {P : A → Prop}
    (hadd : ∀ a b, P a → P b → P (a + b)) (hhom : ∀ i a, a ∈ 𝒜 i → P a) : ∀ x, P x := fun x ↦ by
  rw [← proj_zero_add_proj_one 𝒜 x]
  exact hadd _ _ (hhom 0 _ (proj_mem 𝒜 0 x)) (hhom 1 _ (proj_mem 𝒜 1 x))

private lemma split_hom₂_ce {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] {P : A → A → Prop}
    (haddL : ∀ a₁ a₂ b, P a₁ b → P a₂ b → P (a₁ + a₂) b)
    (haddR : ∀ a b₁ b₂, P a b₁ → P a b₂ → P a (b₁ + b₂))
    (hhom : ∀ i j a b, a ∈ 𝒜 i → b ∈ 𝒜 j → P a b) : ∀ x y, P x y :=
  split_hom_ce 𝒜 (fun _ _ h1 h2 y ↦ haddL _ _ y (h1 y) (h2 y))
    (fun i a ha ↦ split_hom_ce 𝒜 (haddR a) (fun j b hb ↦ hhom i j a b ha hb))

private lemma eq_zero_of_forall_dual_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {x : V} (hx : ∀ f : Module.Dual K V, f x = 0) : x = 0 := by
  let b := Module.Basis.ofVectorSpace K V
  exact b.ext_elem fun i ↦ by simpa [Module.Basis.coord_apply] using hx (b.coord i)

private lemma mul_mul_eq_zero_ce {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {mul : A →ₗ[K] A →ₗ[K] A}
    (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul) (u v w : A) : mul (mul u v) w = 0 := by
  revert u v
  exact split_hom₂_ce 𝒜 (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) fun i j a b ha hb ↦ by
      rw [((isLeftLeibnizSuper_iff 𝒜).mp hL).2 _ _ _ _ ha hb w,
        ((isLSuper_iff 𝒜).mp hLs).2 _ _ _ _ ha hb w, sub_self]

private lemma isNovikovSuper_of_isLeftLeibniz_isL_ce {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul) :
    IsNovikovSuper 𝒜 mul := by
  have h0 := mul_mul_eq_zero_ce hL hLs
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  rw [isNovikovSuper_iff, isLeftSymmSuper_iff, isRSuper_iff]
  refine ⟨⟨hmul, fun i j u v hu hv w ↦ ?_⟩,
    ⟨hmul, fun _ _ _ _ _ _ _ ↦ by rw [h0, h0, smul_zero]⟩⟩
  simp only [LinearMap.mulAssociator_apply, h0, zero_sub, smul_neg, neg_inj]
  exact ((isLSuper_iff 𝒜).mp hLs).2 i j u v hu hv w

private lemma isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov_ce {K A : Type*} [Field K]
    [CharZero K] [AddCommGroup A] [Module K A] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    IsLeftLeibnizSuper 𝒜 mul ∧ IsLSuper 𝒜 mul := by
  obtain ⟨hLeib, hLrep⟩ := (isLeftLeibnizLSuperRep_iff_semidirect 𝒜 𝒜).mp
    (isLeftLeibnizLSuperRep_adjoint_of_isPseudoEuclideanNovikovSuper 𝒜 hPN)
  have hmul : IsHomogeneousBilinearMap 𝒜 0 mul := ((isLeftSymmSuper_iff 𝒜).mp
    ((isNovikovSuper_iff 𝒜).mp ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).2.1).1).1
  refine ⟨(isLeftLeibnizSuper_iff 𝒜).mpr ⟨hmul, fun i j u v hu hv w ↦ ?_⟩,
    (isLSuper_iff 𝒜).mpr ⟨hmul, fun i j u v hu hv w ↦ ?_⟩⟩
  · simpa [semidirectMul_def, koszulSign_smul_eq_ite] using congrArg Prod.fst
      (((isLeftLeibnizSuper_iff _).mp hLeib).2 i j (u, 0) (v, 0)
        (mem_semidirectGrading_iff.mpr ⟨hu, zero_mem _⟩)
        (mem_semidirectGrading_iff.mpr ⟨hv, zero_mem _⟩) (w, 0))
  · simpa [semidirectMul_def, koszulSign_smul_eq_ite] using congrArg Prod.fst
      (((isLSuper_iff _).mp hLrep).2 i j (u, 0) (v, 0)
        (mem_semidirectGrading_iff.mpr ⟨hu, zero_mem _⟩)
        (mem_semidirectGrading_iff.mpr ⟨hv, zero_mem _⟩) (w, 0))

private lemma zmod2_eq_add_one_of_ne_ce {k j : ZMod 2} (h : j ≠ k) : j = k + 1 := by
  revert k j h; decide

private lemma zmod2_eq_add_one_of_add_ne_zero {i j : ZMod 2} (h : i + j ≠ 0) : j = i + 1 := by
  revert i j h; decide

private lemma zmod2_eq_of_add_ne_one {i j : ZMod 2} (h : i + j ≠ 1) : j = i + 1 + 1 := by
  revert i j h; decide

private lemma zmod2_eq_add_two_of_add_ne_one {a b : ZMod 2} (h : a + b ≠ 1) : a = b + 1 + 1 := by
  revert a b h; decide

private lemma zmod2_cot_right (j k : ZMod 2) : k + (j + k + 1) + 0 = j + 1 := by
  revert j k; decide

private lemma zmod2_cot_left (j k : ZMod 2) : j + (j + k + 1) + 0 = k + 1 := by
  revert j k; decide

private lemma dual_eval_proj_of_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {𝒱 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒱] {k : ZMod 2} {f : Module.Dual K V}
    (hf : f ∈ dualGrading 𝒱 k) (x : V) : f (proj 𝒱 k x) = f x := by
  conv_rhs => rw [← proj_zero_add_proj_one 𝒱 x, map_add]
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [mem_dualGrading_iff.mp hf (proj 𝒱 1 x) (by simpa using proj_mem 𝒱 1 x), add_zero]
  · rw [mem_dualGrading_iff.mp hf (proj 𝒱 0 x)
      (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using proj_mem 𝒱 0 x), zero_add]

private lemma dual_eval_proj_ne_of_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {𝒱 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒱] {k j : ZMod 2} {f : Module.Dual K V}
    (hf : f ∈ dualGrading 𝒱 k) (hjk : j ≠ k) (x : V) : f (proj 𝒱 j x) = 0 :=
  mem_dualGrading_iff.mp hf _ (zmod2_eq_add_one_of_ne_ce hjk ▸ proj_mem 𝒱 j x)

private lemma ks_cot_skew1 (i j k : ZMod 2) :
    koszulSign i j * (koszulSign j (i + k) * koszulSign k i) = koszulSign (i + j) k := by
  revert i j k; decide

private lemma ks_cot_skew2 (i j k : ZMod 2) :
    koszulSign i j * (koszulSign j (i + k) * koszulSign k j) = 1 := by
  revert i j k; decide

private lemma ks_cot_assoc1 (i j k : ZMod 2) :
    koszulSign i (j + k) * koszulSign k i = koszulSign i j := by
  revert i j k; decide

private lemma ks_cot_assoc2 (i j k : ZMod 2) :
    koszulSign i (j + k) * koszulSign j k * koszulSign j i = koszulSign (i + j) k := by
  revert i j k; decide

private lemma ks_dual_shift (k d i : ZMod 2) :
    koszulSign 1 (d + i) * koszulSign (k + 1) (d + i) = koszulSign k (d + i) := by
  revert k d i; decide

private lemma ks_odd_skew_h {i j k : ZMod 2} (h : i + j + k = 1) :
    koszulSign i j * koszulSign k i = 1 := by revert i j k h; decide

private lemma ks_odd_skew_f {i j k : ZMod 2} (h : i + j + k = 1) :
    koszulSign i j * koszulSign k j = 1 := by revert i j k h; decide

private lemma ks_odd_assoc_g {i j k : ZMod 2} (h : i + j + k = 1) :
    koszulSign k i = koszulSign i j := by revert i j k h; decide

private lemma ks_odd_assoc_h {i j k : ZMod 2} (h : i + j + k = 1) :
    koszulSign j k * koszulSign j i = 1 := by revert i j k h; decide

/-! ### Even cotangent extension `T*(A)` (Theorem `\ref{constriction}` and Corollary `\ref{PP}`) -/

section EvenCotangent

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]

/-- Cotangent extension multiplication `*` on `T*(A) = A × A*` (Theorem `\ref{constriction}`):
`(u + f) * (v + g) = u • v + (L_u^•)*(g) - (-1)^(|u||v|) (L_v^⋆)*(f)`. -/
def cotangentMul (mul star : A →ₗ[K] A →ₗ[K] A) :
    (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) :=
  let _ := decompositionDualGrading 𝒜
  semidirectMul 𝒜 (dualGrading 𝒜) mul (-(dualAction 𝒜 𝒜 0 star)) (dualAction 𝒜 𝒜 0 mul)

theorem cotangentMul_def (mul star : A →ₗ[K] A →ₗ[K] A) :
    cotangentMul 𝒜 mul star =
      let _ := decompositionDualGrading 𝒜
      semidirectMul 𝒜 (dualGrading 𝒜) mul (-(dualAction 𝒜 𝒜 0 star)) (dualAction 𝒜 𝒜 0 mul) := by
  rfl

/-- Homogeneous evaluation of `cotangentMul`. -/
theorem cotangentMul_apply_of_mem (mul star : A →ₗ[K] A →ₗ[K] A) {i j : ZMod 2}
    {u v : A} {f g : Module.Dual K A} (hf : f ∈ dualGrading 𝒜 i) (hv : v ∈ 𝒜 j) :
    cotangentMul 𝒜 mul star (u, f) (v, g) =
      (mul u v, dualAction 𝒜 𝒜 0 mul u g - koszulSign i j • dualAction 𝒜 𝒜 0 star v f) := by
  let _ := decompositionDualGrading 𝒜
  rw [cotangentMul_def, semidirectMul_apply_of_mem 𝒜 (dualGrading 𝒜) mul _ _ hf hv]
  simp only [LinearMap.neg_apply, smul_neg, sub_eq_add_neg]

/-- Canonical even bilinear form `⟨u + f, v + g⟩_c = f(v) + (-1)^(|u||v|) g(u)` on
`T*(A) = A × A*` (Theorem `\ref{constriction}`). -/
def cotangentForm : LinearMap.BilinForm K (A × Module.Dual K A) :=
  LinearMap.mk₂ K (fun p q ↦ p.2 q.1 + q.2 (parityInvolution 𝒜 p.1))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_add])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_add])

theorem cotangentForm_def (p q : A × Module.Dual K A) :
    cotangentForm 𝒜 p q = p.2 q.1 + q.2 (parityInvolution 𝒜 p.1) := by rfl

@[simp] theorem cotangentForm_apply (u v : A) (f g : Module.Dual K A) :
    cotangentForm 𝒜 (u, f) (v, g) = f v + g (parityInvolution 𝒜 u) := by rfl

/-- Homogeneous evaluation of `cotangentForm`: `⟨(u, f), (v, g)⟩_c = f(v) + (-1)^(|u||v|) g(u)`. -/
theorem cotangentForm_apply_of_mem {i j : ZMod 2} {u v : A} {f g : Module.Dual K A}
    (hu : u ∈ 𝒜 i) (hg : g ∈ dualGrading 𝒜 j) :
    cotangentForm 𝒜 (u, f) (v, g) = f v + koszulSign i j • g u := by
  rw [cotangentForm_apply]; congr 1
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [parityInvolution_of_mem_zero 𝒜 hu]; simp
  · rw [parityInvolution_of_mem_zero 𝒜 hu]; simp
  · rw [parityInvolution_of_mem_one 𝒜 hu, map_neg,
      mem_dualGrading_iff.mp hg u (by simpa using hu), neg_zero, koszulSign_zero_right, one_smul]
  · rw [parityInvolution_of_mem_one 𝒜 hu, map_neg]; simp

/-- `(T*(A), ⟨·,·⟩_c)` is an even pseudo-Euclidean superspace. -/
theorem isPseudoEuclideanSuperspace_cotangentForm :
    IsPseudoEuclideanSuperspace (semidirectGrading 𝒜 (dualGrading 𝒜)) 0 (cotangentForm 𝒜) := by
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionSemidirectGrading 𝒜 (dualGrading 𝒜)
  have hHom : IsHomogeneousForm (semidirectGrading 𝒜 (dualGrading 𝒜)) 0 (cotangentForm 𝒜) :=
    isHomogeneousForm_iff.mpr fun i j ⟨u, f⟩ ⟨v, g⟩ hp hq hij ↦ by
      obtain ⟨hu, hf⟩ := mem_semidirectGrading_iff.mp hp
      obtain ⟨hv, hg⟩ := mem_semidirectGrading_iff.mp hq
      have hj : j = i + 1 := zmod2_eq_add_one_of_add_ne_zero hij
      have hi : i = j + 1 := zmod2_eq_add_one_of_add_ne_zero (by rwa [add_comm])
      rw [cotangentForm_apply_of_mem 𝒜 hu hg, mem_dualGrading_iff.mp hf v (hj ▸ hv),
        mem_dualGrading_iff.mp hg u (hi ▸ hu), smul_zero, add_zero]
  have hSy : IsSuperSymmForm (semidirectGrading 𝒜 (dualGrading 𝒜)) (cotangentForm 𝒜) :=
    isSuperSymmForm_iff.mpr fun i j ⟨u, f⟩ ⟨v, g⟩ hp hq ↦ by
      obtain ⟨hu, hf⟩ := mem_semidirectGrading_iff.mp hp
      obtain ⟨hv, hg⟩ := mem_semidirectGrading_iff.mp hq
      rw [cotangentForm_apply_of_mem 𝒜 hv hf, cotangentForm_apply_of_mem 𝒜 hu hg]
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp [add_comm]
      · rw [mem_dualGrading_iff.mp hg u (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hu),
          mem_dualGrading_iff.mp hf v (by simpa using hv)]; simp
      · rw [mem_dualGrading_iff.mp hg u (by simpa using hu),
          mem_dualGrading_iff.mp hf v (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hv)]
        simp
      · simp; ring
  refine isPseudoEuclideanSuperspace_iff.mpr
    ⟨hHom, hSy, (nondegenerate_iff_separatingLeft hHom hSy).mpr fun ⟨u, f⟩ h ↦ ?_⟩
  have hf0 : f = 0 := LinearMap.ext fun v ↦ by simpa using h (v, 0)
  have hu0 : u = 0 := by
    have hp0 : parityInvolution 𝒜 u = 0 := eq_zero_of_forall_dual_eq_zero fun g ↦ by
      have hg := h (0, g)
      simpa only [cotangentForm_apply, map_zero, zero_add] using hg
    have hinv := parityInvolution_involutive 𝒜 u; rw [hp0, map_zero] at hinv; exact hinv.symm
  exact Prod.ext hu0 hf0

/-- Explicit associated product `⊳` on `T*(A) = A × A*` (Theorem `\ref{constriction}`):
`(v + g) ⊳ (w + h) = v ⋆ w - g ∘ R_w^• + (-1)^(|v||w|) h ∘ R_v^•`. -/
def cotangentAssociatedProd (mul star : A →ₗ[K] A →ₗ[K] A) :
    (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) :=
  LinearMap.mk₂ K
    (fun p q ↦ (star p.1 q.1, -(p.2.comp (rightMul 𝒜 mul q.1)) +
      q.2.comp (rightMul 𝒜 mul (proj 𝒜 0 p.1) +
        (parityInvolution 𝒜).comp (rightMul 𝒜 mul (proj 𝒜 1 p.1)))))
    (fun _ _ _ ↦ Prod.ext (by simp) (LinearMap.ext fun _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.comp_apply]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp) (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp) (LinearMap.ext fun _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.comp_apply]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp) (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.comp_apply, smul_eq_mul]; ring))

theorem cotangentAssociatedProd_def (mul star : A →ₗ[K] A →ₗ[K] A) (p q : A × Module.Dual K A) :
    cotangentAssociatedProd 𝒜 mul star p q =
      (star p.1 q.1, -(p.2.comp (rightMul 𝒜 mul q.1)) +
        q.2.comp (rightMul 𝒜 mul (proj 𝒜 0 p.1) +
          (parityInvolution 𝒜).comp (rightMul 𝒜 mul (proj 𝒜 1 p.1)))) := by rfl

/-- Homogeneous evaluation of `cotangentAssociatedProd`. -/
theorem cotangentAssociatedProd_apply_of_mem (mul star : A →ₗ[K] A →ₗ[K] A) {j k : ZMod 2}
    {v w : A} {g h : Module.Dual K A} (hv : v ∈ 𝒜 j) (hh : h ∈ dualGrading 𝒜 k) :
    cotangentAssociatedProd 𝒜 mul star (v, g) (w, h) =
      (star v w, -(g.comp (rightMul 𝒜 mul w)) + koszulSign j k • h.comp (rightMul 𝒜 mul v)) := by
  rw [cotangentAssociatedProd_def]
  refine Prod.ext rfl (LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, units_smul_lm_apply_ce]
  congr 1
  rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [proj_of_mem_same 𝒜 hv, proj_of_mem_ne 𝒜 hv (by decide)]; simp
  · rw [proj_of_mem_ne 𝒜 hv (by decide), proj_of_mem_same 𝒜 hv, map_zero, LinearMap.zero_apply,
      zero_add, parityInvolution_apply, map_sub]
    rcases eq_zero_or_eq_one k with rfl | rfl
    · rw [dual_eval_proj_of_mem hh, dual_eval_proj_ne_of_mem hh (by decide)]; simp
    · rw [dual_eval_proj_ne_of_mem hh (by decide), dual_eval_proj_of_mem hh]; simp

/-- **Theorem `\ref{constriction}`:** Let `(A, •)` be a left-Leibniz `L`-superalgebra and let `⋆`
be an even bilinear map satisfying identities (a), (c), (d), and (e) of Proposition
`\ref{Pr associe}`. Then `(T*(A), *, ⟨·,·⟩_c)` is an even pseudo-Euclidean left-Leibniz
`L`-superalgebra (and hence Novikov superalgebra), with explicit associated product `⊳`. -/
theorem cotangentExtension_theorem {mul star : A →ₗ[K] A →ₗ[K] A}
    (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (hstar : IsHomogeneousBilinearMap 𝒜 0 star) (ha : IsSuperSkewBilin 𝒜 star)
    (hc : ∀ u v w : A, star u (star v w) = 0) (hd : ∀ u v w : A, mul u (star v w) = 0)
    (he : ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      star (mul u v) w = -(koszulSign i j • star v (mul u w))) :
    IsLeftLeibnizSuper (semidirectGrading 𝒜 (dualGrading 𝒜)) (cotangentMul 𝒜 mul star) ∧
      IsLSuper (semidirectGrading 𝒜 (dualGrading 𝒜)) (cotangentMul 𝒜 mul star) ∧
      IsPseudoEuclideanNovikovSuper (semidirectGrading 𝒜 (dualGrading 𝒜)) 0
        (cotangentForm 𝒜) (cotangentMul 𝒜 mul star) ∧
      IsAssociatedProd (cotangentForm 𝒜) (cotangentMul 𝒜 mul star)
        (cotangentAssociatedProd 𝒜 mul star) := by
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionSemidirectGrading 𝒜 (dualGrading 𝒜)
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  obtain ⟨hLeib, hLrep⟩ := (isLeftLeibnizLSuperRep_iff_semidirect 𝒜 (dualGrading 𝒜)).mp
    (isLeftLeibnizLSuperRep_dual_of_identities 𝒜 hL hLs hstar hc hd he)
  have hPE := isPseudoEuclideanSuperspace_cotangentForm 𝒜
  have hNov := isNovikovSuper_of_isLeftLeibniz_isL_ce hLeib hLrep
  have hlhs : ∀ {i j k : ZMod 2} {u v w : A} {f g h : Module.Dual K A},
      u ∈ 𝒜 i → f ∈ dualGrading 𝒜 i → v ∈ 𝒜 j → g ∈ dualGrading 𝒜 j →
      w ∈ 𝒜 k → h ∈ dualGrading 𝒜 k →
      cotangentForm 𝒜 (cotangentMul 𝒜 mul star (u, f) (v, g)) (w, h) =
        -(koszulSign i j • g (mul u w)) + f (star v w) + koszulSign (i + j) k • h (mul u v) := by
    intro i j k u v w f g h hu hf hv hg _ hh
    rw [cotangentMul_apply_of_mem 𝒜 mul star hf hv,
      cotangentForm_apply_of_mem 𝒜 (by simpa using hmul hu hv) hh, LinearMap.sub_apply,
      units_smul_lm_apply_ce, dualAction_apply_of_mem 𝒜 𝒜 0 mul hu hg w, zero_add,
      dualAction_apply_of_mem 𝒜 𝒜 0 star hv hf w, zero_add, smul_neg, sub_neg_eq_add, smul_smul,
      koszulSign_comm i j, koszulSign_mul_self, one_smul]
  have hskew : IsLeftMulSkew (semidirectGrading 𝒜 (dualGrading 𝒜))
      (cotangentForm 𝒜) (cotangentMul 𝒜 mul star) :=
    (isLeftMulSkew_iff _).mpr fun i j ⟨u, f⟩ ⟨v, g⟩ hp hq ↦
      split_hom_ce (semidirectGrading 𝒜 (dualGrading 𝒜))
        (fun _ _ h1 h2 ↦ by simp only [map_add, smul_add, neg_add, h1, h2]) fun k ⟨w, h⟩ hr ↦ by
          obtain ⟨hu, hf⟩ := mem_semidirectGrading_iff.mp hp
          obtain ⟨hv, hg⟩ := mem_semidirectGrading_iff.mp hq
          obtain ⟨hw, hh⟩ := mem_semidirectGrading_iff.mp hr
          rw [hlhs hu hf hv hg hw hh, cotangentMul_apply_of_mem 𝒜 mul star hf hw]
          have hmul_mem : dualAction 𝒜 𝒜 0 mul u h -
              koszulSign i k • dualAction 𝒜 𝒜 0 star w f ∈ dualGrading 𝒜 (i + k) := by
            have hm1 := (isHomogeneousAction_iff.mp (isHomogeneousAction_dualAction 𝒜 𝒜
              (isHomogeneousAction_zero_mul hmul))) i k u h hu hh
            have hs : dualAction 𝒜 𝒜 0 star w f ∈ dualGrading 𝒜 (i + k) := by
              have hm2 := (isHomogeneousAction_iff.mp (isHomogeneousAction_dualAction 𝒜 𝒜
                (isHomogeneousAction_zero_mul hstar))) k i w f hw hf
              simpa [add_comm] using hm2
            refine sub_mem (by simpa using hm1) ?_
            rw [koszulSign_smul_eq_ite]; split_ifs <;> [exact neg_mem hs; exact hs]
          rw [cotangentForm_apply_of_mem 𝒜 hv hmul_mem, LinearMap.sub_apply, units_smul_lm_apply_ce,
            dualAction_apply_of_mem 𝒜 𝒜 0 mul hu hh v, zero_add,
            dualAction_apply_of_mem 𝒜 𝒜 0 star hw hf v, zero_add, smul_neg, sub_neg_eq_add,
            smul_smul, koszulSign_comm i k, koszulSign_mul_self, one_smul, ha hw hv, map_neg,
            map_units_smul_ce]
          simp only [smul_add, smul_neg, smul_smul, neg_add, neg_neg,
            ks_cot_skew1, ks_cot_skew2, one_smul]; ring
  have hassoc : IsAssociatedProd (cotangentForm 𝒜) (cotangentMul 𝒜 mul star)
      (cotangentAssociatedProd 𝒜 mul star) := isAssociatedProd_iff.mpr <|
    split_hom_ce (semidirectGrading 𝒜 (dualGrading 𝒜))
      (fun _ _ h1 h2 q r ↦ by simp [h1 q r, h2 q r]) fun i ⟨u, f⟩ hp ↦
      split_hom₂_ce (semidirectGrading 𝒜 (dualGrading 𝒜))
        (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
        fun j k ⟨v, g⟩ ⟨w, h⟩ hq hr ↦ by
          obtain ⟨hu, hf⟩ := mem_semidirectGrading_iff.mp hp
          obtain ⟨hv, hg⟩ := mem_semidirectGrading_iff.mp hq
          obtain ⟨hw, hh⟩ := mem_semidirectGrading_iff.mp hr
          rw [hlhs hu hf hv hg hw hh, cotangentAssociatedProd_apply_of_mem 𝒜 mul star hv hh]
          have hmem2 : -(g.comp (rightMul 𝒜 mul w)) +
              koszulSign j k • h.comp (rightMul 𝒜 mul v) ∈ dualGrading 𝒜 (j + k) := by
            refine add_mem (neg_mem (mem_dualGrading_iff.mpr fun x hx ↦ ?_)) ?_
            · have hrx := (isHomogeneousAction_iff.mp (isHomogeneousAction_zero_rightMul hmul))
                k (j + k + 1) w x hw hx
              rw [zmod2_cot_right] at hrx; exact mem_dualGrading_iff.mp hg _ hrx
            · have hm : h.comp (rightMul 𝒜 mul v) ∈ dualGrading 𝒜 (j + k) :=
                mem_dualGrading_iff.mpr fun x hx ↦ by
                  have hrx := (isHomogeneousAction_iff.mp
                    (isHomogeneousAction_zero_rightMul hmul)) j (j + k + 1) v x hv hx
                  rw [zmod2_cot_left] at hrx; exact mem_dualGrading_iff.mp hh _ hrx
              rw [koszulSign_smul_eq_ite]; split_ifs <;> [exact neg_mem hm; exact hm]
          rw [cotangentForm_apply_of_mem 𝒜 hu hmem2, LinearMap.add_apply, LinearMap.neg_apply,
            LinearMap.comp_apply, units_smul_lm_apply_ce, LinearMap.comp_apply,
            rightMul_apply_of_mem 𝒜 mul hw hu, rightMul_apply_of_mem 𝒜 mul hv hu,
            map_units_smul_ce, map_units_smul_ce, smul_add, smul_neg, smul_smul, smul_smul,
            smul_smul, ks_cot_assoc1, ks_cot_assoc2]; ring
  exact ⟨hLeib, hLrep, (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨hPE, hNov, hskew⟩, hassoc⟩

/-- **Corollary `\ref{PP}`:** For any pseudo-Euclidean Novikov superalgebra `(A, •, B)` with
associated product `⋆`, `(T*(A), *, ⟨·,·⟩_c)` is an even pseudo-Euclidean Novikov superalgebra. -/
theorem cotangentExtension_of_isPseudoEuclideanNovikovSuper [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul star : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (hstar : IsAssociatedProd B mul star) :
    IsPseudoEuclideanNovikovSuper (semidirectGrading 𝒜 (dualGrading 𝒜)) 0
      (cotangentForm 𝒜) (cotangentMul 𝒜 mul star) := by
  obtain ⟨hL, hLs⟩ := isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov_ce hPN
  obtain ⟨hPE, _, hskew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  exact (cotangentExtension_theorem 𝒜 hL hLs (hstar.isHomogeneousBilinearMap_zero hPE hmul)
    (hstar.isSuperSkewBilin hPE hmul hskew) (hstar.star_star_eq_zero hPN)
    (hstar.mul_star_eq_zero hPN) (fun _ _ _ _ hu hv w ↦ hstar.mul_star_comm hPN hu hv w)).2.2.1

end EvenCotangent

/-! ### Odd cotangent extension `(Π T*)(A)` (Proposition `\ref{rep1-b}`,
    Theorem `\ref{constriction1}`, Corollary, and purely even Example) -/

section ParityShiftDual

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
variable (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
variable (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱]

/-- Parity-shifted dual action `(φ*)^Π : A → End(Π(V*))` equipped with the Manin parity-shift sign
`(-1)^(d + |u|) Π ∘ φ*(u) ∘ Π⁻¹` (repaired form for Theorem `\ref{constriction1}`). -/
def parityShiftDualAction (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) :
    A →ₗ[K] ParityShift (Module.Dual K V) →ₗ[K] ParityShift (Module.Dual K V) :=
  LinearMap.mk₂ K
    (fun u pf ↦ ParityShift.ofVal
      (koszulSign 1 d • dualAction 𝒜 𝒱 d φ (parityInvolution 𝒜 u) pf.val))
    (fun _ _ _ ↦ ParityShift.ext (by simp only [map_add, LinearMap.add_apply, smul_add]; rfl))
    (fun _ _ _ ↦ ParityShift.ext (LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, ParityShift.val_smul, smul_eq_mul,
        mul_units_smul_ce]))
    (fun _ _ _ ↦ ParityShift.ext (by simp only [ParityShift.val_add, map_add, smul_add]))
    (fun _ _ _ ↦ ParityShift.ext (LinearMap.ext fun _ ↦ by
      simp only [ParityShift.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mul_units_smul_ce]))

theorem parityShiftDualAction_def (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V)
    (u : A) (pf : ParityShift (Module.Dual K V)) :
    parityShiftDualAction 𝒜 𝒱 d φ u pf =
      ParityShift.ofVal
        (koszulSign 1 d • dualAction 𝒜 𝒱 d φ (parityInvolution 𝒜 u) pf.val) := by rfl

/-- Underlying functional of `parityShiftDualAction` on homogeneous `u ∈ 𝒜 i`: carries the Manin
sign `(-1)^(d + i)`. -/
theorem parityShiftDualAction_val_of_mem (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) {i : ZMod 2}
    {u : A} (hu : u ∈ 𝒜 i) (pf : ParityShift (Module.Dual K V)) :
    (parityShiftDualAction 𝒜 𝒱 d φ u pf).val =
      koszulSign 1 (d + i) • dualAction 𝒜 𝒱 d φ u pf.val := by
  rw [parityShiftDualAction_def]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [parityInvolution_of_mem_zero 𝒜 hu, add_zero]
  · rw [parityInvolution_of_mem_one 𝒜 hu, map_neg, LinearMap.neg_apply, smul_neg]
    rcases eq_zero_or_eq_one d with rfl | rfl <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- Evaluation of `parityShiftDualAction` on homogeneous `u ∈ 𝒜 i` and `pf ∈ Π(V*)_k`. -/
theorem parityShiftDualAction_apply_of_mem (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) {i k : ZMod 2}
    {u : A} {pf : ParityShift (Module.Dual K V)} (hu : u ∈ 𝒜 i)
    (hpf : pf ∈ parityShiftGrading (dualGrading 𝒱) k) (x : V) :
    (parityShiftDualAction 𝒜 𝒱 d φ u pf).val x = -(koszulSign k (d + i) • pf.val (φ u x)) := by
  rw [parityShiftDualAction_val_of_mem 𝒜 𝒱 d φ hu pf, units_smul_lm_apply_ce,
    dualAction_apply_of_mem 𝒜 𝒱 d φ hu (mem_parityShiftGrading_iff.mp hpf) x, smul_neg, smul_smul,
    ks_dual_shift]

/-- `parityShiftDualAction` preserves homogeneity of parity `d`. -/
theorem isHomogeneousAction_parityShiftDualAction {d : ZMod 2} {φ : A →ₗ[K] V →ₗ[K] V}
    (hφ : IsHomogeneousAction 𝒜 𝒱 d φ) :
    IsHomogeneousAction 𝒜 (parityShiftGrading (dualGrading 𝒱)) d
      (parityShiftDualAction 𝒜 𝒱 d φ) :=
  isHomogeneousAction_iff.mpr fun i k u pf hu hpf ↦ by
    rw [mem_parityShiftGrading_iff, parityShiftDualAction_val_of_mem 𝒜 𝒱 d φ hu pf]
    have hmem : dualAction 𝒜 𝒱 d φ u pf.val ∈ dualGrading 𝒱 (i + k + d + 1) := by
      have h := (isHomogeneousAction_iff.mp (isHomogeneousAction_dualAction 𝒜 𝒱 hφ))
        i (k + 1) u pf.val hu (mem_parityShiftGrading_iff.mp hpf)
      have heq : i + (k + 1) + d = i + k + d + 1 := by ring
      rwa [heq] at h
    rw [koszulSign_smul_eq_ite]; split_ifs <;> [exact neg_mem hmem; exact hmem]

end ParityShiftDual

section OddCotangent

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]

/-- General form of Proposition `\ref{rep1-b}`: for a left-Leibniz `L`-superalgebra `(A, •)` and an
even bilinear map `⋆` satisfying identities (c), (d), and (e) of Proposition `\ref{Pr associe}`,
the pair `(-((L^⋆)*)^Π, ((L^•)*)^Π)` defines a representation of `A` on `Π(A*)`. -/
theorem isLeftLeibnizLSuperRep_parityShiftDual_of_identities {mul star : A →ₗ[K] A →ₗ[K] A}
    (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (hstar : IsHomogeneousBilinearMap 𝒜 0 star)
    (hc : ∀ u v w : A, star u (star v w) = 0) (hd : ∀ u v w : A, mul u (star v w) = 0)
    (he : ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      star (mul u v) w = -(koszulSign i j • star v (mul u w))) :
    let _ := decompositionDualGrading 𝒜
    let _ := decompositionParityShift (dualGrading 𝒜)
    IsLeftLeibnizLSuperRep 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul
      (-(parityShiftDualAction 𝒜 𝒜 0 star)) (parityShiftDualAction 𝒜 𝒜 0 mul) := by
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionParityShift (dualGrading 𝒜)
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  have hmulA : IsHomogeneousAction 𝒜 𝒜 0 mul := isHomogeneousAction_zero_mul hmul
  have hstarA : IsHomogeneousAction 𝒜 𝒜 0 star := isHomogeneousAction_zero_mul hstar
  have hrep := (isLeftLeibnizLSuperRep_iff 𝒜 (dualGrading 𝒜) hL hLs
    (isHomogeneousAction_dualAction 𝒜 𝒜 hstarA).neg
    (isHomogeneousAction_dualAction 𝒜 𝒜 hmulA)).mp
    (isLeftLeibnizLSuperRep_dual_of_identities 𝒜 hL hLs hstar hc hd he)
  obtain ⟨hll, hlr, hlm, hrr, hrl⟩ := hrep
  have hp_mem : ∀ {i : ZMod 2} {u : A}, u ∈ 𝒜 i → parityInvolution 𝒜 u ∈ 𝒜 i := fun {i u} hu ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rwa [parityInvolution_of_mem_zero 𝒜 hu]
    · rw [parityInvolution_of_mem_one 𝒜 hu]; exact neg_mem hu
  have hp_mul : ∀ u v : A,
      parityInvolution 𝒜 (mul u v) = mul (parityInvolution 𝒜 u) (parityInvolution 𝒜 v) :=
    split_hom₂_ce 𝒜 (fun _ _ _ h1 h2 ↦ by
        simp only [map_add, LinearMap.add_apply, h1, h2])
      (fun _ _ _ h1 h2 ↦ by simp only [map_add, h1, h2])
      fun i j u v hu hv ↦ by
        have huv : mul u v ∈ 𝒜 (i + j) := by simpa using hmul hu hv
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [parityInvolution_of_mem_zero 𝒜 hu, parityInvolution_of_mem_zero 𝒜 hv,
            parityInvolution_of_mem_zero 𝒜 huv]
        · rw [parityInvolution_of_mem_zero 𝒜 hu, parityInvolution_of_mem_one 𝒜 hv,
            parityInvolution_of_mem_one 𝒜 (by simpa using huv), map_neg]
        · rw [parityInvolution_of_mem_one 𝒜 hu, parityInvolution_of_mem_zero 𝒜 hv,
            parityInvolution_of_mem_one 𝒜 (by simpa using huv), map_neg, LinearMap.neg_apply]
        · rw [parityInvolution_of_mem_one 𝒜 hu, parityInvolution_of_mem_one 𝒜 hv,
            parityInvolution_of_mem_zero 𝒜
              (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using huv),
            map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  rw [isLeftLeibnizLSuperRep_iff 𝒜 (parityShiftGrading (dualGrading 𝒜)) hL hLs
    (isHomogeneousAction_parityShiftDualAction 𝒜 𝒜 hstarA).neg
    (isHomogeneousAction_parityShiftDualAction 𝒜 𝒜 hmulA)]
  refine ⟨fun i j u v hu hv ↦ LinearMap.ext fun pf ↦ ParityShift.ext ?_,
    fun u v ↦ LinearMap.ext fun pf ↦ ParityShift.ext ?_,
    fun u v ↦ LinearMap.ext fun pf ↦ ParityShift.ext ?_,
    fun u v ↦ LinearMap.ext fun pf ↦ ParityShift.ext ?_,
    fun u v ↦ LinearMap.ext fun pf ↦ ParityShift.ext ?_⟩
  · have h := LinearMap.congr_fun (hll (hp_mem hu) (hp_mem hv)) pf.val
    simpa only [supercommutator_linearMap_apply, LinearMap.zero_apply, ParityShift.val_sub,
      ParityShift.val_zero, val_units_smul_ps, parityShiftDualAction_def, koszulSign_zero_right,
      one_smul] using h
  · have h := LinearMap.congr_fun (hlr (parityInvolution 𝒜 u) (parityInvolution 𝒜 v)) pf.val
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, ParityShift.val_neg,
      parityShiftDualAction_def, koszulSign_zero_right, one_smul, hp_mul] using h
  · have h := LinearMap.congr_fun (hlm (parityInvolution 𝒜 u) (parityInvolution 𝒜 v)) pf.val
    simpa only [LinearMap.zero_apply, ParityShift.val_zero, parityShiftDualAction_def,
      koszulSign_zero_right, one_smul, hp_mul] using h
  · have h := LinearMap.congr_fun (hrr (parityInvolution 𝒜 u) (parityInvolution 𝒜 v)) pf.val
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_neg, LinearMap.zero_apply,
      ParityShift.val_zero, parityShiftDualAction_def, koszulSign_zero_right, one_smul] using h
  · have h := LinearMap.congr_fun (hrl (parityInvolution 𝒜 u) (parityInvolution 𝒜 v)) pf.val
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, ParityShift.val_neg,
      LinearMap.zero_apply, ParityShift.val_zero, parityShiftDualAction_def,
      koszulSign_zero_right, one_smul] using h

/-- **Proposition `\ref{rep1-b}`:** For a pseudo-Euclidean Novikov superalgebra `(A, •, B)` with
associated product `⋆`, the pair `(-((L^⋆)*)^Π, ((L^•)*)^Π)` defines a representation of `A` on
`Π(A*)`. -/
theorem isLeftLeibnizLSuperRep_parityShiftDual [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul star : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (hstar : IsAssociatedProd B mul star) :
    let _ := decompositionDualGrading 𝒜
    let _ := decompositionParityShift (dualGrading 𝒜)
    IsLeftLeibnizLSuperRep 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul
      (-(parityShiftDualAction 𝒜 𝒜 0 star)) (parityShiftDualAction 𝒜 𝒜 0 mul) := by
  obtain ⟨hL, hLs⟩ := isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov_ce hPN
  have hPE := ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).1
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  exact isLeftLeibnizLSuperRep_parityShiftDual_of_identities 𝒜 hL hLs
    (hstar.isHomogeneousBilinearMap_zero hPE hmul) (hstar.star_star_eq_zero hPN)
    (hstar.mul_star_eq_zero hPN) (fun _ _ _ _ hu hv w ↦ hstar.mul_star_comm hPN hu hv w)

/-- Odd cotangent extension multiplication `*` on `(Π T*)(A) = A × Π(A*)` (repaired Theorem
`\ref{constriction1}` with Manin parity-shift sign). -/
def oddCotangentMul (mul star : A →ₗ[K] A →ₗ[K] A) :
    (A × ParityShift (Module.Dual K A)) →ₗ[K]
      (A × ParityShift (Module.Dual K A)) →ₗ[K] (A × ParityShift (Module.Dual K A)) :=
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionParityShift (dualGrading 𝒜)
  semidirectMul 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul
    (-(parityShiftDualAction 𝒜 𝒜 0 star)) (parityShiftDualAction 𝒜 𝒜 0 mul)

theorem oddCotangentMul_def (mul star : A →ₗ[K] A →ₗ[K] A) :
    oddCotangentMul 𝒜 mul star =
      let _ := decompositionDualGrading 𝒜
      let _ := decompositionParityShift (dualGrading 𝒜)
      semidirectMul 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul
        (-(parityShiftDualAction 𝒜 𝒜 0 star)) (parityShiftDualAction 𝒜 𝒜 0 mul) := by rfl

/-- Homogeneous evaluation of `oddCotangentMul`. -/
theorem oddCotangentMul_apply_of_mem (mul star : A →ₗ[K] A →ₗ[K] A) {i j : ZMod 2}
    {u v : A} {pf pg : ParityShift (Module.Dual K A)}
    (hpf : pf ∈ parityShiftGrading (dualGrading 𝒜) i) (hv : v ∈ 𝒜 j) :
    oddCotangentMul 𝒜 mul star (u, pf) (v, pg) =
      (mul u v, parityShiftDualAction 𝒜 𝒜 0 mul u pg -
        koszulSign i j • parityShiftDualAction 𝒜 𝒜 0 star v pf) := by
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionParityShift (dualGrading 𝒜)
  rw [oddCotangentMul_def,
    semidirectMul_apply_of_mem 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul _ _ hpf hv]
  simp only [LinearMap.neg_apply, smul_neg, sub_eq_add_neg]

/-- Canonical odd bilinear form `⟨u + Π(f), v + Π(g)⟩_c = f(v) + g(u)` on
`(Π T*)(A) = A × Π(A*)` (agrees with `f(v) + (-1)^(|u||v|) g(u)` on all homogeneous pairs since the
form is odd). -/
def oddCotangentForm : LinearMap.BilinForm K (A × ParityShift (Module.Dual K A)) :=
  LinearMap.mk₂ K (fun p q ↦ p.2.val q.1 + q.2.val p.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, ParityShift.val_add, map_add,
      LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, ParityShift.val_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul, mul_add])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, ParityShift.val_add, map_add,
      LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, ParityShift.val_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul, mul_add])

theorem oddCotangentForm_def (p q : A × ParityShift (Module.Dual K A)) :
    oddCotangentForm p q = p.2.val q.1 + q.2.val p.1 := by rfl

@[simp] theorem oddCotangentForm_apply (u v : A) (pf pg : ParityShift (Module.Dual K A)) :
    oddCotangentForm (u, pf) (v, pg) = pf.val v + pg.val u := by rfl

omit [DirectSum.Decomposition 𝒜] in
/-- On homogeneous pairs in `A ⊕ Π(A*)`, `oddCotangentForm` equals `f(v) + (-1)^(|u||v|) g(u)`. -/
theorem oddCotangentForm_apply_of_mem {i j : ZMod 2} {u v : A}
    {pf pg : ParityShift (Module.Dual K A)} (hu : u ∈ 𝒜 i)
    (hpg : pg ∈ parityShiftGrading (dualGrading 𝒜) j) :
    oddCotangentForm (u, pf) (v, pg) = pf.val v + koszulSign i j • pg.val u := by
  rw [oddCotangentForm_apply]; congr 1
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp
  · simp
  · simp
  · have hgu : pg.val u = 0 := mem_dualGrading_iff.mp (mem_parityShiftGrading_iff.mp hpg) u
      (by simpa [show (1 : ZMod 2) + 1 + 1 = 1 by decide] using hu)
    simp [hgu]

/-- `((Π T*)(A), ⟨·,·⟩_c)` is an odd pseudo-Euclidean superspace. -/
theorem isPseudoEuclideanSuperspace_oddCotangentForm :
    IsPseudoEuclideanSuperspace (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜))) 1
      (oddCotangentForm (K := K) (A := A)) := by
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionParityShift (dualGrading 𝒜)
  let _ := decompositionSemidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜))
  have hHom : IsHomogeneousForm (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜))) 1
      (oddCotangentForm (K := K) (A := A)) := isHomogeneousForm_iff.mpr fun i j p q hp hq hij ↦ by
    obtain ⟨hu, hpf⟩ := mem_semidirectGrading_iff.mp hp
    obtain ⟨hv, hpg⟩ := mem_semidirectGrading_iff.mp hq
    have heq := zmod2_eq_of_add_ne_one hij; subst heq
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    have hv' : q.1 ∈ 𝒜 (i + 1 + 1) := by simpa [h2, add_assoc] using hv
    have hu' : p.1 ∈ 𝒜 ((i + 1 + 1) + 1 + 1) := by simpa [h2, add_assoc] using hu
    rw [oddCotangentForm_def, mem_dualGrading_iff.mp (mem_parityShiftGrading_iff.mp hpf) _ hv',
      mem_dualGrading_iff.mp (mem_parityShiftGrading_iff.mp hpg) _ hu', add_zero]
  have hSy : IsSuperSymmForm (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
      (oddCotangentForm (K := K) (A := A)) := isSuperSymmForm_iff.mpr fun i j p q hp hq ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [(isHomogeneousForm_iff.mp hHom) 0 0 q p hq hp (by decide),
        (isHomogeneousForm_iff.mp hHom) 0 0 p q hp hq (by decide), smul_zero]
    · simp [oddCotangentForm_def, add_comm]
    · simp [oddCotangentForm_def, add_comm]
    · rw [(isHomogeneousForm_iff.mp hHom) 1 1 q p hq hp (by decide),
        (isHomogeneousForm_iff.mp hHom) 1 1 p q hp hq (by decide), smul_zero]
  refine isPseudoEuclideanSuperspace_iff.mpr
    ⟨hHom, hSy, (nondegenerate_iff_separatingLeft hHom hSy).mpr fun ⟨u, pf⟩ h ↦ ?_⟩
  exact Prod.ext (eq_zero_of_forall_dual_eq_zero fun g ↦ by simpa using h (0, ParityShift.ofVal g))
    (ParityShift.ext (LinearMap.ext fun v ↦ by simpa using h (v, 0)))

/-- Explicit associated product `⊳` on `(Π T*)(A) = A × Π(A*)` (Theorem `\ref{constriction1}`):
`(v + Π g) ⊳ (w + Π h) = v ⋆ w - Π(g ∘ R_w^•) + (-1)^(|v||w|) Π(h ∘ R_v^•)`. -/
def oddCotangentAssociatedProd (mul star : A →ₗ[K] A →ₗ[K] A) :
    (A × ParityShift (Module.Dual K A)) →ₗ[K]
      (A × ParityShift (Module.Dual K A)) →ₗ[K] (A × ParityShift (Module.Dual K A)) :=
  LinearMap.mk₂ K
    (fun p q ↦ (star p.1 q.1, ParityShift.ofVal (-(p.2.val.comp (rightMul 𝒜 mul q.1)) +
      q.2.val.comp (rightMul 𝒜 mul (proj 𝒜 0 p.1) -
        (parityInvolution 𝒜).comp (rightMul 𝒜 mul (proj 𝒜 1 p.1))))))
    (fun _ _ _ ↦ Prod.ext (by simp) (ParityShift.ext (LinearMap.ext fun _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, ParityShift.val_add, map_add, map_sub,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply]
      ring)))
    (fun _ _ _ ↦ Prod.ext (by simp) (ParityShift.ext (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, ParityShift.val_smul, map_smul, map_sub,
        LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, smul_eq_mul]; ring)))
    (fun _ _ _ ↦ Prod.ext (by simp) (ParityShift.ext (LinearMap.ext fun _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, ParityShift.val_add, map_add, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply]; ring)))
    (fun _ _ _ ↦ Prod.ext (by simp) (ParityShift.ext (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, ParityShift.val_smul, map_smul,
        LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, smul_eq_mul]; ring)))

theorem oddCotangentAssociatedProd_def (mul star : A →ₗ[K] A →ₗ[K] A)
    (p q : A × ParityShift (Module.Dual K A)) :
    oddCotangentAssociatedProd 𝒜 mul star p q =
      (star p.1 q.1, ParityShift.ofVal (-(p.2.val.comp (rightMul 𝒜 mul q.1)) +
        q.2.val.comp (rightMul 𝒜 mul (proj 𝒜 0 p.1) -
          (parityInvolution 𝒜).comp (rightMul 𝒜 mul (proj 𝒜 1 p.1))))) := by rfl

/-- Homogeneous evaluation of `oddCotangentAssociatedProd`. -/
theorem oddCotangentAssociatedProd_apply_of_mem (mul star : A →ₗ[K] A →ₗ[K] A) {j k : ZMod 2}
    {v w : A} {pg ph : ParityShift (Module.Dual K A)} (hv : v ∈ 𝒜 j)
    (hph : ph ∈ parityShiftGrading (dualGrading 𝒜) k) :
    oddCotangentAssociatedProd 𝒜 mul star (v, pg) (w, ph) =
      (star v w, -ParityShift.ofVal (pg.val.comp (rightMul 𝒜 mul w)) +
        koszulSign j k • ParityShift.ofVal (ph.val.comp (rightMul 𝒜 mul v))) := by
  rw [oddCotangentAssociatedProd_def]
  refine Prod.ext rfl (ParityShift.ext (LinearMap.ext fun x ↦ ?_))
  simp only [ParityShift.val_add, ParityShift.val_neg, val_units_smul_ps, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sub_apply, units_smul_lm_apply_ce]
  congr 1
  rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [proj_of_mem_same 𝒜 hv, proj_of_mem_ne 𝒜 hv (by decide)]; simp
  · rw [proj_of_mem_ne 𝒜 hv (by decide), proj_of_mem_same 𝒜 hv, map_zero, LinearMap.zero_apply,
      zero_sub, map_neg, parityInvolution_apply, map_sub]
    have hh : ph.val ∈ dualGrading 𝒜 (k + 1) := mem_parityShiftGrading_iff.mp hph
    rcases eq_zero_or_eq_one k with rfl | rfl
    · rw [zero_add] at hh
      rw [dual_eval_proj_ne_of_mem hh (by decide), dual_eval_proj_of_mem hh]; simp
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hh
      rw [dual_eval_proj_of_mem hh, dual_eval_proj_ne_of_mem hh (by decide)]; simp

/-- **Theorem `\ref{constriction1}` (repaired with the Manin parity-shift sign):** Let `(A, •)` be
a left-Leibniz `L`-superalgebra and let `⋆` be an even bilinear map satisfying identities (a), (c),
(d), and (e) of Proposition `\ref{Pr associe}`. Then `((Π T*)(A), *, ⟨·,·⟩_c)` is an odd
pseudo-Euclidean left-Leibniz `L`-superalgebra (and hence Novikov superalgebra), with explicit
associated product `⊳`. -/
theorem oddCotangentExtension_theorem {mul star : A →ₗ[K] A →ₗ[K] A}
    (hL : IsLeftLeibnizSuper 𝒜 mul) (hLs : IsLSuper 𝒜 mul)
    (hstar : IsHomogeneousBilinearMap 𝒜 0 star) (ha : IsSuperSkewBilin 𝒜 star)
    (hc : ∀ u v w : A, star u (star v w) = 0) (hd : ∀ u v w : A, mul u (star v w) = 0)
    (he : ∀ ⦃i j : ZMod 2⦄ ⦃u v : A⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : A,
      star (mul u v) w = -(koszulSign i j • star v (mul u w))) :
    IsLeftLeibnizSuper (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
        (oddCotangentMul 𝒜 mul star) ∧
      IsLSuper (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
        (oddCotangentMul 𝒜 mul star) ∧
      IsPseudoEuclideanNovikovSuper (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜))) 1
        oddCotangentForm (oddCotangentMul 𝒜 mul star) ∧
      IsAssociatedProd oddCotangentForm (oddCotangentMul 𝒜 mul star)
        (oddCotangentAssociatedProd 𝒜 mul star) := by
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionParityShift (dualGrading 𝒜)
  let _ := decompositionSemidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜))
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  obtain ⟨hLeib, hLrep⟩ :=
    (isLeftLeibnizLSuperRep_iff_semidirect 𝒜 (parityShiftGrading (dualGrading 𝒜))).mp
      (isLeftLeibnizLSuperRep_parityShiftDual_of_identities 𝒜 hL hLs hstar hc hd he)
  have hPE := isPseudoEuclideanSuperspace_oddCotangentForm (K := K) 𝒜
  have hNov := isNovikovSuper_of_isLeftLeibniz_isL_ce hLeib hLrep
  have hvanish : ∀ {a b : ZMod 2} {x : A} {pf : ParityShift (Module.Dual K A)},
      x ∈ 𝒜 a → pf ∈ parityShiftGrading (dualGrading 𝒜) b → a + b ≠ 1 → pf.val x = 0 :=
    fun hx hpf hab ↦ mem_dualGrading_iff.mp (mem_parityShiftGrading_iff.mp hpf) _
      (zmod2_eq_add_two_of_add_ne_one hab ▸ hx)
  have hlhs : ∀ {i j k : ZMod 2} {u v w : A} {pf pg ph : ParityShift (Module.Dual K A)},
      u ∈ 𝒜 i → pf ∈ parityShiftGrading (dualGrading 𝒜) i →
      v ∈ 𝒜 j → pg ∈ parityShiftGrading (dualGrading 𝒜) j →
      w ∈ 𝒜 k → ph ∈ parityShiftGrading (dualGrading 𝒜) k →
      oddCotangentForm (oddCotangentMul 𝒜 mul star (u, pf) (v, pg)) (w, ph) =
        -(koszulSign i j • pg.val (mul u w)) + pf.val (star v w) + ph.val (mul u v) := by
    intro i j k u v w pf pg ph hu hpf hv hpg _ _
    rw [oddCotangentMul_apply_of_mem 𝒜 mul star hpf hv, oddCotangentForm_apply,
      ParityShift.val_sub, LinearMap.sub_apply, val_units_smul_ps, units_smul_lm_apply_ce,
      parityShiftDualAction_apply_of_mem 𝒜 𝒜 0 mul hu hpg w, zero_add,
      parityShiftDualAction_apply_of_mem 𝒜 𝒜 0 star hv hpf w, zero_add,
      smul_neg, sub_neg_eq_add, smul_smul, koszulSign_comm i j, koszulSign_mul_self, one_smul]
  have hskew : IsLeftMulSkew (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
      oddCotangentForm (oddCotangentMul 𝒜 mul star) :=
    (isLeftMulSkew_iff _).mpr fun i j ⟨u, pf⟩ ⟨v, pg⟩ hp hq ↦
      split_hom_ce (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
        (fun _ _ h1 h2 ↦ by simp only [map_add, smul_add, neg_add, h1, h2])
        fun k ⟨w, ph⟩ hr ↦ by
          obtain ⟨hu, hpf⟩ := mem_semidirectGrading_iff.mp hp
          obtain ⟨hv, hpg⟩ := mem_semidirectGrading_iff.mp hq
          obtain ⟨hw, hph⟩ := mem_semidirectGrading_iff.mp hr
          rw [hlhs hu hpf hv hpg hw hph, oddCotangentMul_apply_of_mem 𝒜 mul star hpf hw,
            oddCotangentForm_apply, ParityShift.val_sub, LinearMap.sub_apply, val_units_smul_ps,
            units_smul_lm_apply_ce, parityShiftDualAction_apply_of_mem 𝒜 𝒜 0 mul hu hph v,
            zero_add, parityShiftDualAction_apply_of_mem 𝒜 𝒜 0 star hw hpf v, zero_add,
            smul_neg, sub_neg_eq_add, smul_smul, koszulSign_comm i k, koszulSign_mul_self, one_smul,
            ha hw hv, map_neg, map_units_smul_ce]
          by_cases hsum : i + j + k = 1
          · rw [smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul,
              ks_odd_skew_h hsum, ks_odd_skew_f hsum, one_smul, one_smul]; ring
          · have hguw : pg.val (mul u w) = 0 :=
              hvanish (by simpa using hmul hu hw) hpg (fun h' ↦ hsum (by rw [← h']; ring))
            have hfvw : pf.val (star v w) = 0 :=
              hvanish (by simpa using hstar hv hw) hpf (fun h' ↦ hsum (by rw [← h']; ring))
            have hhuv : ph.val (mul u v) = 0 := hvanish (by simpa using hmul hu hv) hph hsum
            simp [hguw, hfvw, hhuv]
  have hassoc : IsAssociatedProd oddCotangentForm (oddCotangentMul 𝒜 mul star)
      (oddCotangentAssociatedProd 𝒜 mul star) := isAssociatedProd_iff.mpr <|
    split_hom_ce (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
      (fun _ _ h1 h2 q r ↦ by simp [h1 q r, h2 q r]) fun i ⟨u, pf⟩ hp ↦
      split_hom₂_ce (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
        (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
        fun j k ⟨v, pg⟩ ⟨w, ph⟩ hq hr ↦ by
          obtain ⟨hu, hpf⟩ := mem_semidirectGrading_iff.mp hp
          obtain ⟨hv, hpg⟩ := mem_semidirectGrading_iff.mp hq
          obtain ⟨hw, hph⟩ := mem_semidirectGrading_iff.mp hr
          rw [hlhs hu hpf hv hpg hw hph, oddCotangentAssociatedProd_apply_of_mem 𝒜 mul star hv hph,
            oddCotangentForm_apply, ParityShift.val_add, ParityShift.val_neg, val_units_smul_ps,
            LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
            units_smul_lm_apply_ce, LinearMap.comp_apply, rightMul_apply_of_mem 𝒜 mul hw hu,
            rightMul_apply_of_mem 𝒜 mul hv hu, map_units_smul_ce, map_units_smul_ce, smul_smul]
          by_cases hsum : i + j + k = 1
          · rw [ks_odd_assoc_g hsum, ks_odd_assoc_h hsum, one_smul]; ring
          · have hguw : pg.val (mul u w) = 0 :=
              hvanish (by simpa using hmul hu hw) hpg (fun h' ↦ hsum (by rw [← h']; ring))
            have hhuv : ph.val (mul u v) = 0 := hvanish (by simpa using hmul hu hv) hph hsum
            simp [hguw, hhuv]
  exact ⟨hLeib, hLrep, (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨hPE, hNov, hskew⟩, hassoc⟩

/-- **Corollary (after Theorem `\ref{constriction1}`):** For any pseudo-Euclidean Novikov
superalgebra `(A, •, B)` with associated product `⋆`, `((Π T*)(A), *, ⟨·,·⟩_c)` is an odd
pseudo-Euclidean Novikov superalgebra. -/
theorem oddCotangentExtension_of_isPseudoEuclideanNovikovSuper [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul star : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (hstar : IsAssociatedProd B mul star) :
    IsPseudoEuclideanNovikovSuper (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜))) 1
      oddCotangentForm (oddCotangentMul 𝒜 mul star) := by
  obtain ⟨hL, hLs⟩ := isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov_ce hPN
  obtain ⟨hPE, _, hskew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  have hmul := ((isLeftLeibnizSuper_iff 𝒜).mp hL).1
  exact (oddCotangentExtension_theorem 𝒜 hL hLs (hstar.isHomogeneousBilinearMap_zero hPE hmul)
    (hstar.isSuperSkewBilin hPE hmul hskew) (hstar.star_star_eq_zero hPN)
    (hstar.mul_star_eq_zero hPN) (fun _ _ _ _ hu hv w ↦ hstar.mul_star_comm hPN hu hv w)).2.2.1

end OddCotangent

section PurelyEvenExample

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Multiplication on `H = A ⊕ A*` (`H₀ = A`, `H₁ = A*`) for an ordinary left-Leibniz `L`-algebra
`(A, •)` (Example preceding Proposition `\ref{rep1-b}`):
`(u + f) * (v + g) = u • v + (L_u^•)*(g) - (L_v^⋆)*(f)`. -/
def evenAlgebraOddCotangentMul (mul star : A →ₗ[K] A →ₗ[K] A) :
    (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) :=
  LinearMap.mk₂ K (fun p q ↦ (mul p.1 q.1, -(q.2.comp (mul p.1)) + p.2.comp (star q.1)))
    (fun _ _ _ ↦ Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp; ring))
    (fun _ _ _ ↦ Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp; ring))
    (fun _ _ _ ↦ Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp))

theorem evenAlgebraOddCotangentMul_def (mul star : A →ₗ[K] A →ₗ[K] A)
    (p q : A × Module.Dual K A) :
    evenAlgebraOddCotangentMul mul star p q =
      (mul p.1 q.1, -(q.2.comp (mul p.1)) + p.2.comp (star q.1)) := by rfl

@[simp] theorem evenAlgebraOddCotangentMul_apply (mul star : A →ₗ[K] A →ₗ[K] A)
    (u v : A) (f g : Module.Dual K A) :
    evenAlgebraOddCotangentMul mul star (u, f) (v, g) =
      (mul u v, -(g.comp (mul u)) + f.comp (star v)) := by rfl

/-- Canonical odd bilinear form `⟨u + f, v + g⟩_c = f(v) + g(u)` on `H = A ⊕ A*`
(Example preceding Proposition `\ref{rep1-b}`). -/
def evenAlgebraOddCotangentForm : LinearMap.BilinForm K (A × Module.Dual K A) :=
  LinearMap.mk₂ K (fun p q ↦ p.2 q.1 + q.2 p.1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [mul_add])

theorem evenAlgebraOddCotangentForm_def (p q : A × Module.Dual K A) :
    evenAlgebraOddCotangentForm p q = p.2 q.1 + q.2 p.1 := by rfl

@[simp] theorem evenAlgebraOddCotangentForm_apply (u v : A) (f g : Module.Dual K A) :
    evenAlgebraOddCotangentForm (u, f) (v, g) = f v + g u := by rfl

/-- **Example (preceding Proposition `\ref{rep1-b}`, repaired to left-Leibniz `L`-algebras):**
Given an ordinary left-Leibniz `L`-algebra `(A, •)` and a bilinear map `⋆` satisfying identities
(a), (c), (d), and (e) of Proposition `\ref{Pr associe}`, `H = A ⊕ A*` (`H₀ = A`, `H₁ = A*`)
endowed with `evenAlgebraOddCotangentMul` and `evenAlgebraOddCotangentForm` is an odd
pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_evenAlgebraOddCotangent {mul star : A →ₗ[K] A →ₗ[K] A}
    (hL : IsLeftLeibnizSuper (purelyEvenGrading K A) mul)
    (hLs : IsLSuper (purelyEvenGrading K A) mul)
    (ha : ∀ u v : A, star u v = -(star v u)) (hc : ∀ u v w : A, star u (star v w) = 0)
    (hd : ∀ u v w : A, mul u (star v w) = 0)
    (he : ∀ u v w : A, star (mul u v) w = -(star v (mul u w))) :
    IsPseudoEuclideanNovikovSuper (prodGrading K A (Module.Dual K A)) 1
      evenAlgebraOddCotangentForm (evenAlgebraOddCotangentMul mul star) := by
  have h0 : ∀ u v w : A, mul (mul u v) w = 0 := mul_mul_eq_zero_ce hL hLs
  have hLs' : ∀ u v w : A, mul u (mul v w) = mul v (mul u w) := fun u v w ↦ by
    simpa using ((isLSuper_iff _).mp hLs).2 0 0 u v trivial trivial w
  have hHom : IsHomogeneousForm (prodGrading K A (Module.Dual K A)) 1
      (evenAlgebraOddCotangentForm (K := K) (A := A)) :=
    isHomogeneousForm_iff.mpr fun i j p q hp hq hij ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp [evenAlgebraOddCotangentForm_def,
          (mem_prodGrading_zero_iff K A (Module.Dual K A)).mp hp,
          (mem_prodGrading_zero_iff K A (Module.Dual K A)).mp hq]
      · exact absurd rfl hij
      · exact absurd (by decide : (1 : ZMod 2) + 0 = 1) hij
      · simp [evenAlgebraOddCotangentForm_def,
          (mem_prodGrading_one_iff K A (Module.Dual K A)).mp hp,
          (mem_prodGrading_one_iff K A (Module.Dual K A)).mp hq]
  have hSy : IsSuperSymmForm (prodGrading K A (Module.Dual K A))
      (evenAlgebraOddCotangentForm (K := K) (A := A)) :=
    isSuperSymmForm_iff.mpr fun i j p q hp hq ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [(isHomogeneousForm_iff.mp hHom) 0 0 q p hq hp (by decide),
          (isHomogeneousForm_iff.mp hHom) 0 0 p q hp hq (by decide), smul_zero]
      · simp [evenAlgebraOddCotangentForm_def, add_comm]
      · simp [evenAlgebraOddCotangentForm_def, add_comm]
      · rw [(isHomogeneousForm_iff.mp hHom) 1 1 q p hq hp (by decide),
          (isHomogeneousForm_iff.mp hHom) 1 1 p q hp hq (by decide), smul_zero]
  have hPE : IsPseudoEuclideanSuperspace (prodGrading K A (Module.Dual K A)) 1
      evenAlgebraOddCotangentForm := isPseudoEuclideanSuperspace_iff.mpr
    ⟨hHom, hSy, (nondegenerate_iff_separatingLeft hHom hSy).mpr fun ⟨u, f⟩ h ↦
      Prod.ext (eq_zero_of_forall_dual_eq_zero fun g ↦ by simpa using h (0, g))
        (LinearMap.ext fun v ↦ by simpa using h (v, 0))⟩
  have hmul_even : IsHomogeneousBilinearMap (prodGrading K A (Module.Dual K A)) 0
      (evenAlgebraOddCotangentMul mul star) := fun i j p q hp hq ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hp hq <;>
      simp [evenAlgebraOddCotangentMul_def, hp, hq, show (1 : ZMod 2) + 1 + 0 = 0 by decide]
  have hLrep : IsLSuper (prodGrading K A (Module.Dual K A)) (evenAlgebraOddCotangentMul mul star) :=
    (isLSuper_iff _).mpr ⟨hmul_even, fun i j p q hp hq r ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hp hq <;>
        refine Prod.ext ?_ (LinearMap.ext fun x ↦ ?_) <;>
        simp [evenAlgebraOddCotangentMul_def, hp, hq, hLs', he]⟩
  have hLeib : IsLeftLeibnizSuper (prodGrading K A (Module.Dual K A))
      (evenAlgebraOddCotangentMul mul star) := (isLeftLeibnizSuper_iff _).mpr ⟨hmul_even,
    fun i j p q hp hq r ↦ by
      rw [((isLSuper_iff _).mp hLrep).2 i j p q hp hq r, sub_self]
      refine Prod.ext (h0 p.1 q.1 r.1) (LinearMap.ext fun x ↦ ?_)
      simp [evenAlgebraOddCotangentMul_def, h0, hc, hd]⟩
  have hskew : IsLeftMulSkew (prodGrading K A (Module.Dual K A))
      evenAlgebraOddCotangentForm (evenAlgebraOddCotangentMul mul star) :=
    (isLeftMulSkew_iff _).mpr fun i j p q hp hq r ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hp hq <;>
        simp [evenAlgebraOddCotangentForm_def, evenAlgebraOddCotangentMul_def, hp, hq, ha r.1 q.1]
  exact (isPseudoEuclideanNovikovSuper_iff _).mpr
    ⟨hPE, isNovikovSuper_of_isLeftLeibniz_isL_ce hLeib hLrep, hskew⟩

end PurelyEvenExample

end Papers.arxiv_2605_20775
