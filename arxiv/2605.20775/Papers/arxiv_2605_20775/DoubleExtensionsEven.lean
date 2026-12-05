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

public import Papers.arxiv_2605_20775.DoubleExtensionsBase

/-!
# Even Double Extensions and Odd Double Extensions of Even Bases

Formalization of Sections 4.3.1–4.3.2 (and even-form admissibility from Section 6.2) of Saïd
Benayadi, Sofiane Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras:
Structure and Properties* (`arXiv:2605.20775`):

- Section 4.3.1 (even double extensions of even or odd bases): admissibility predicate
  `IsEvenAdmissible` (`Eq. \eqref{eq:claim2}`, Definition L3582), Lemma `\ref{Lemma1}`,
  Lemma `\ref{Lemma2}`, unified Theorem `isPseudoEuclideanNovikovSuper_evenDoubleExt`,
  Theorem `\ref{double-ex1}`, and Remark `\ref{TT}`.
- Section 4.3.2 (odd double extensions of even bases) and unified odd-extension helpers:
  `oddCentralForm`, Lemma `\ref{Lemma3}`, admissibility predicate `IsOddAdmissibleEven` (repaired
  `Eq. \eqref{eq:claim4}`, Definition L3582), unified `oddDoubleExtSemiDirect_iff`, repaired
  Lemma `\ref{Lemma4}`, unified `isPseudoEuclideanNovikovSuper_oddDoubleExt`, repaired Theorem
  `\ref{double-ex2}`, general nilpotency equivalence `oddDoubleExt_isNilpotentSuper_iff`, and
  Proposition `\ref{nil-ex}`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Sections 4.3.1–4.3.2 (lines
  1912–2363) and Section 6.2 (admissibility Definition, lines 3582–3608).

## Formalization Notes

- Lemma `\ref{Lemma4}` and Theorem `\ref{double-ex2}` (`Eq. \eqref{eq:claim4}`, lines 2177–2288)
  omit the Koszul sign `(-1)^|u|` in `D(u • v) = (-1)^|u| u • D(v)` and omit `b₀ ∈ ker ξ*`
  (equivalently `∀ u, ⟨ξ u, b₀⟩_B = 0`). Both repaired conditions are formalized in
  `IsOddAdmissibleEven`, `lemma4_oddSemiDirectEven_iff`, and `theorem_double_ex2`.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

private lemma eq_zero_of_eq_neg_even {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) :
    a = 0 := by
  have h2 : (2 : K) * a = 0 := by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma map_units_smul_even {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (u : ℤˣ) (x : V) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private def prodLift {K B : Type*} [Field K] [AddCommGroup B] [Module K B]
    (f : B →ₗ[K] B) (φ : B →ₗ[K] K) : (B × K) →ₗ[K] (B × K) :=
  (f.prod φ).comp (LinearMap.fst K B K)

/-! ### Even double extensions (Lemmas 1–2, Theorem `double-ex1`, Remark `TT`) -/

section EvenDoubleExt

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B]

/-- Even admissibility of `(D, ξ, b₀)` on a pseudo-Euclidean Novikov superalgebra `(B, ℬ, form,
mul)` (System `\eqref{eq:claim2}` and Definition L3582). Works for both even and odd forms. -/
structure IsEvenAdmissible (ℬ : ZMod 2 → Submodule K B) (form : LinearMap.BilinForm K B)
    (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ : B) : Prop where
  /-- `D` is even and `form`-antisymmetric. -/
  skew_D : IsSuperSkewEnd ℬ form 0 D
  /-- `ξ` is even. -/
  hom_ξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 0
  /-- `b₀` is even. -/
  b₀_mem : b₀ ∈ ℬ 0
  /-- `ξ(u • v) = 0`. -/
  ξ_mul : ∀ u v : B, ξ (mul u v) = 0
  /-- `ξ(u) • v = 0`. -/
  mul_ξ_left : ∀ u v : B, mul (ξ u) v = 0
  /-- `D(u) • v = 0`. -/
  mul_D_left : ∀ u v : B, mul (D u) v = 0
  /-- `u • ξ(v) = (-1)^(|u||v|) v • ξ(u)`. -/
  mul_ξ_comm : ∀ ⦃i j : ZMod 2⦄ ⦃u v : B⦄, u ∈ ℬ i → v ∈ ℬ j →
    mul u (ξ v) = koszulSign i j • mul v (ξ u)
  /-- `D(u • v) = u • D(v)`. -/
  D_mul : ∀ u v : B, D (mul u v) = mul u (D v)
  /-- `D(ξ(u)) = u • b₀` (equivalently `D ∘ ξ = R^•_{b₀}`). -/
  D_comp_ξ : ∀ u : B, D (ξ u) = mul u b₀
  /-- `ξ² = 0`. -/
  ξ_sq : ξ.comp ξ = 0
  /-- `ξ ∘ D = 0`. -/
  ξ_comp_D : ξ.comp D = 0
  /-- `L^•_{b₀} = 0`. -/
  leftMul_b₀ : ∀ v : B, mul b₀ v = 0
  /-- `b₀ ∈ ker ξ`. -/
  ξ_b₀ : ξ b₀ = 0

/-- Central-extension cocycle `μ(u, v) = -⟨ξ u, v⟩_B` for even double extensions. -/
def evenDoubleExtCentralForm (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) :
    LinearMap.BilinForm K B := -(form.comp ξ LinearMap.id)
theorem evenDoubleExtCentralForm_def (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) :
    evenDoubleExtCentralForm form ξ = -(form.comp ξ LinearMap.id) := by rfl
@[simp] theorem evenDoubleExtCentralForm_apply (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B)
    (u v : B) : evenDoubleExtCentralForm form ξ u v = -form (ξ u) v := by
  rw [evenDoubleExtCentralForm_def, LinearMap.BilinForm.neg_apply, LinearMap.BilinForm.comp_apply,
    LinearMap.id_apply]

/-- Extended derivation `D̃(u + α e) = D u - ⟨b₀, u⟩_B e` (`Eq. \eqref{eq:double-tilde}`). -/
def evenDoubleExtTildeD (form : LinearMap.BilinForm K B) (D : B →ₗ[K] B) (b₀ : B) :
    (B × K) →ₗ[K] (B × K) := prodLift D (-(form b₀))
@[simp] theorem evenDoubleExtTildeD_apply (form : LinearMap.BilinForm K B) (D : B →ₗ[K] B)
    (b₀ : B) (x : B × K) : evenDoubleExtTildeD form D b₀ x = (D x.1, -form b₀ x.1) := by rfl

/-- Extended endomorphism `ξ̃(u + α e) = ξ u` (`Eq. \eqref{eq:double-tilde}`). -/
def evenDoubleExtTildeXi (ξ : B →ₗ[K] B) : (B × K) →ₗ[K] (B × K) := prodLift ξ 0
@[simp] theorem evenDoubleExtTildeXi_apply (ξ : B →ₗ[K] B) (x : B × K) :
    evenDoubleExtTildeXi ξ x = (ξ x.1, 0) := by rfl

/-- Lemma `\ref{Lemma1}` (L1939; valid for both even `p = 0` and odd `p = 1` forms). -/
theorem lemma1_evenCentralExt_iff [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p : ZMod 2} {form : LinearMap.BilinForm K B}
    {mul : B →ₗ[K] B →ₗ[K] B} {ξ : B →ₗ[K] B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 0) :
    (IsLeftLeibnizSuper (centralExtGrading ℬ p)
        (centralExtMul mul (evenDoubleExtCentralForm form ξ)) ∧
      IsLSuper (centralExtGrading ℬ p)
        (centralExtMul mul (evenDoubleExtCentralForm form ξ))) ↔
      ((∀ u v : B, ξ (mul u v) = 0) ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : B⦄, u ∈ ℬ i → v ∈ ℬ j →
          mul u (ξ v) = koszulSign i j • mul v (ξ u)) := by
  have heq : evenDoubleExtCentralForm form ξ = doubleExtCentralForm ℬ 0 form ξ := by
    ext u v; simp [parityTwist_zero]
  simpa [heq, add_zero] using doubleExtCentral_isLeftLeibniz_and_isL_iff hPN hξ

/-- Lemma `\ref{Lemma2}` (L1965; valid for both even `p = 0` and odd `p = 1` forms). -/
theorem lemma2_evenSemiDirect_iff {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {p : ZMod 2} {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B}
    {b₀ : B} (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul)
    (hD : IsSuperSkewEnd ℬ form 0 D) (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 0)
    (hb₀ : b₀ ∈ ℬ 0) :
    IsAlmostSemiDirectContext (centralExtGrading ℬ p) 0
      (centralExtMul mul (evenDoubleExtCentralForm form ξ))
      (evenDoubleExtTildeD form D b₀) (evenDoubleExtTildeXi ξ) (b₀, 0) 0 ↔
      IsEvenAdmissible ℬ form mul D ξ b₀ := by
  have hSymm := (isPseudoEuclideanSuperspace_iff.mp
    ((isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN).1).2.1
  have hDskew : ∀ u v : B, form (D u) v = -form u (D v) := fun u v ↦ by
    have hD' := (isSuperSkewEnd_iff.mp hD).2
    rw [← proj_zero_add_proj_one ℬ u, map_add, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, hD' 0 _ (proj_mem ℬ 0 u) v, hD' 1 _ (proj_mem ℬ 1 u) v]
    simp only [koszulSign_zero_left, one_smul]; ring
  constructor
  · intro hc
    refine
      { skew_D := hD, hom_ξ := hξ, b₀_mem := hb₀
        ξ_mul := fun u v ↦ by simpa using congrArg Prod.fst (hc.ξ_mul (u, 0) (v, 0))
        mul_ξ_left := fun u v ↦ by simpa using congrArg Prod.fst (hc.mul_ξ_left (u, 0) (v, 0))
        mul_D_left := fun u v ↦ by simpa using congrArg Prod.fst (hc.mul_D_left (u, 0) (v, 0))
        mul_ξ_comm := fun i j u v hu hv ↦ by
          simpa using congrArg Prod.fst (hc.mul_ξ_comm (u := (u, 0)) (v := (v, 0))
            (mem_centralExtGrading_iff.mpr ⟨hu, fun _ ↦ rfl⟩)
            (mem_centralExtGrading_iff.mpr ⟨hv, fun _ ↦ rfl⟩))
        D_mul := fun u v ↦ by
          rw [← proj_zero_add_proj_one ℬ u]; simp only [map_add, LinearMap.add_apply]
          have h0 := congrArg Prod.fst (hc.D_mul (i := 0) (u := (proj ℬ 0 u, 0))
            (mem_centralExtGrading_iff.mpr ⟨proj_mem ℬ 0 u, fun _ ↦ rfl⟩) (v, 0))
          have h1 := congrArg Prod.fst (hc.D_mul (i := 1) (u := (proj ℬ 1 u, 0))
            (mem_centralExtGrading_iff.mpr ⟨proj_mem ℬ 1 u, fun _ ↦ rfl⟩) (v, 0))
          simp only [evenDoubleExtTildeD_apply, centralExtMul_apply, koszulSign_zero_right,
            one_smul] at h0 h1
          rw [h0, h1]
        D_comp_ξ := fun u ↦ by
          rw [← proj_zero_add_proj_one ℬ u]; simp only [map_add, LinearMap.add_apply]
          have h0 := congrArg Prod.fst (hc.D_comp_ξ (i := 0) (u := (proj ℬ 0 u, 0))
            (mem_centralExtGrading_iff.mpr ⟨proj_mem ℬ 0 u, fun _ ↦ rfl⟩))
          have h1 := congrArg Prod.fst (hc.D_comp_ξ (i := 1) (u := (proj ℬ 1 u, 0))
            (mem_centralExtGrading_iff.mpr ⟨proj_mem ℬ 1 u, fun _ ↦ rfl⟩))
          simp only [evenDoubleExtTildeD_apply, evenDoubleExtTildeXi_apply, centralExtMul_apply,
            koszulSign_zero_right, one_smul] at h0 h1
          rw [h0, h1]
        ξ_sq := LinearMap.ext fun u ↦ congrArg Prod.fst (LinearMap.congr_fun hc.ξ_sq (u, 0))
        ξ_comp_D := LinearMap.ext fun u ↦ congrArg Prod.fst (LinearMap.congr_fun hc.ξ_comp_D (u, 0))
        leftMul_b₀ := fun v ↦ by simpa using congrArg Prod.fst (hc.leftMul_b₀ (v, 0))
        ξ_b₀ := congrArg Prod.fst hc.ξ_b₀ }
  · intro ha
    have hξ2 : ∀ u, ξ (ξ u) = 0 := fun u ↦ LinearMap.congr_fun ha.ξ_sq u
    have hξD : ∀ u, ξ (D u) = 0 := fun u ↦ LinearMap.congr_fun ha.ξ_comp_D u
    refine
      { ξ_mul := fun x y ↦ Prod.ext (by simpa using ha.ξ_mul x.1 y.1) rfl
        mul_ξ_left := fun x y ↦ Prod.ext (by simpa using ha.mul_ξ_left x.1 y.1) (by simp [hξ2])
        mul_D_left := fun x y ↦ Prod.ext (by simpa using ha.mul_D_left x.1 y.1) (by simp [hξD])
        mul_ξ_comm := fun i j x y hx hy ↦
          Prod.ext
            (by
              simpa using ha.mul_ξ_comm (mem_centralExtGrading_iff.mp hx).1
                (mem_centralExtGrading_iff.mp hy).1)
            (by
              have hx1 := (mem_centralExtGrading_iff.mp hx).1
              have hy1 := (mem_centralExtGrading_iff.mp hy).1
              simp only [centralExtMul_apply, evenDoubleExtTildeXi_apply,
                evenDoubleExtCentralForm_apply, Prod.smul_snd, smul_neg,
                (isSuperSymmForm_iff.mp hSymm) i j _ _ (by simpa using hξ.map_mem hx1)
                  (by simpa using hξ.map_mem hy1), smul_smul, koszulSign_mul_self, one_smul])
        leftMul_b₀ := fun y ↦ Prod.ext (by simpa using ha.leftMul_b₀ y.1) (by simp [ha.ξ_b₀])
        D_comp_ξ := fun _ x _ ↦ Prod.ext (by simp [ha.D_comp_ξ])
          (by simp [doubleExt_form_even_symm hSymm hb₀])
        D_mul := fun _ x _ y ↦ Prod.ext (by simp [ha.D_mul]) (by
          simp only [evenDoubleExtTildeD_apply, centralExtMul_apply,
            evenDoubleExtCentralForm_apply, koszulSign_zero_right, one_smul]
          rw [doubleExt_form_even_mul hPN hb₀, neg_neg, ← ha.D_comp_ξ, hDskew])
        lam_eq_zero := rfl, ξ_b₀ := Prod.ext ha.ξ_b₀ rfl
        D_b₀_of_odd := fun h ↦ absurd h (by decide)
        ξ_sq := LinearMap.ext fun x ↦ Prod.ext (hξ2 x.1) rfl
        ξ_comp_D := LinearMap.ext fun x ↦ Prod.ext (hξD x.1) rfl
        D_sq_of_odd := fun h ↦ absurd h (by decide) }

/-- Even double-extension product (`Eqs. \eqref{Produit1}` and `\eqref{Produit3}`). -/
def evenDoubleExtMul (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B)
    (D ξ : B →ₗ[K] B) (b₀ : B) : (K × B × K) →ₗ[K] (K × B × K) →ₗ[K] (K × B × K) :=
  almostSemiDirectMul (centralExtMul mul (evenDoubleExtCentralForm form ξ))
    (evenDoubleExtTildeD form D b₀) (evenDoubleExtTildeXi ξ) (b₀, 0) 0

@[simp] theorem evenDoubleExtMul_apply (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B)
    (D ξ : B →ₗ[K] B) (b₀ : B) (x y : K × B × K) :
    evenDoubleExtMul form mul D ξ b₀ x y =
      (0, (x.1 * y.1) • b₀ + x.1 • D y.2.1 + y.1 • ξ x.2.1 + mul x.2.1 y.2.1,
        -(x.1 * form b₀ y.2.1) - form (ξ x.2.1) y.2.1) := by
  ext <;> simp [evenDoubleExtMul, sub_eq_add_neg]

theorem evenDoubleExtMul_e_left (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B)
    (D ξ : B →ₗ[K] B) (b₀ : B) (x : K × B × K) :
    evenDoubleExtMul form mul D ξ b₀ doubleExtE x = 0 := by ext <;> simp

theorem evenDoubleExtMul_e_right (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B)
    (D ξ : B →ₗ[K] B) (b₀ : B) (x : K × B × K) :
    evenDoubleExtMul form mul D ξ b₀ x doubleExtE = 0 := by ext <;> simp

theorem evenDoubleExtMul_d_d (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B)
    (D ξ : B →ₗ[K] B) (b₀ : B) :
    evenDoubleExtMul form mul D ξ b₀ doubleExtD doubleExtD = doubleExtInlB b₀ := by ext <;> simp

theorem evenDoubleExtMul_d_inlB (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B)
    (D ξ : B →ₗ[K] B) (b₀ u : B) :
    evenDoubleExtMul form mul D ξ b₀ doubleExtD (doubleExtInlB u) = (0, D u, -form b₀ u) := by
  ext <;> simp

theorem evenDoubleExtMul_inlB_d (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B)
    (D ξ : B →ₗ[K] B) (b₀ u : B) :
    evenDoubleExtMul form mul D ξ b₀ (doubleExtInlB u) doubleExtD = doubleExtInlB (ξ u) := by
  ext <;> simp

/-- Unified theorem covering Theorem `\ref{double-ex1}` (`p = 0`) and Theorem `\ref{double-ex3}`
(`p = 1`). -/
theorem isPseudoEuclideanNovikovSuper_evenDoubleExt [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p : ZMod 2} {form : LinearMap.BilinForm K B}
    {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul)
    (hAdm : IsEvenAdmissible ℬ form mul D ξ b₀) :
    IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 0 p) p (doubleExtForm form 0 p)
      (evenDoubleExtMul form mul D ξ b₀) := by
  have ⟨hPE_B, _, hSkew_B⟩ := (isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN
  have ⟨hH_B, hSymm_B, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE_B
  have hPE : IsPseudoEuclideanSuperspace (doubleExtGrading ℬ 0 p) p (doubleExtForm form 0 p) := by
    have h := isPseudoEuclideanSuperspace_doubleExtForm (p_d := 0) (p_e := p)
      (show IsPseudoEuclideanSuperspace ℬ (0 + p) form by rwa [zero_add])
    rwa [zero_add] at h
  have hH := (lemma1_evenCentralExt_iff hPN hAdm.hom_ξ).mpr ⟨hAdm.ξ_mul, hAdm.mul_ξ_comm⟩
  have hDtilde : TauCeti.LinearMap.IsHomogeneous (evenDoubleExtTildeD form D b₀)
      (centralExtGrading ℬ p) (centralExtGrading ℬ p) 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx; rw [add_zero]
    have hx1 := (mem_centralExtGrading_iff.mp hx).1
    refine mem_centralExtGrading_iff.mpr
      ⟨by simpa using (isSuperSkewEnd_iff.mp hAdm.skew_D).1.map_mem hx1, fun hne ↦ ?_⟩
    simp [(isHomogeneousForm_iff.mp hH_B) 0 i _ _ hAdm.b₀_mem hx1 (by simpa using hne.symm)]
  have hξtilde : TauCeti.LinearMap.IsHomogeneous (evenDoubleExtTildeXi ξ)
      (centralExtGrading ℬ p) (centralExtGrading ℬ p) 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦
      mem_centralExtGrading_iff.mpr
        ⟨by simpa using hAdm.hom_ξ.map_mem (mem_centralExtGrading_iff.mp hx).1, fun _ ↦ rfl⟩
  let _ := decompositionCentralExtGrading ℬ p
  let _ := decompositionAlmostSemiDirectGrading (centralExtGrading ℬ p) 0
  have hSD := (almostSemiDirect_isLeftLeibniz_and_isL_iff hH.1 hH.2 hDtilde hξtilde
    (mem_centralExtGrading_iff.mpr ⟨hAdm.b₀_mem, fun _ ↦ rfl⟩) (fun h ↦ absurd h (by decide))).mpr
    ((lemma2_evenSemiDirect_iff hPN hAdm.skew_D hAdm.hom_ξ hAdm.b₀_mem).mpr hAdm)
  have hNov : IsNovikovSuper (doubleExtGrading ℬ 0 p) (evenDoubleExtMul form mul D ξ b₀) := by
    rw [doubleExtGrading_def]
    exact doubleExt_isNovikovSuper_of_isLeftLeibniz_and_isL hSD.1 hSD.2
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨hPE, hNov,
    (isLeftMulSkew_iff _).mpr fun i j x y hx hy z ↦ ?_⟩
  have ⟨hx1, hx2, _⟩ := mem_doubleExtGrading_iff.mp hx
  have ⟨hy1, hy2, _⟩ := mem_doubleExtGrading_iff.mp hy
  have hDskew : form (D y.2.1) z.2.1 = -form y.2.1 (D z.2.1) := by
    simpa using (isSuperSkewEnd_iff.mp hAdm.skew_D).2 j y.2.1 hy2 z.2.1
  have hb₀_y := doubleExt_form_even_symm hSymm_B hAdm.b₀_mem y.2.1
  have hξ_xy : form y.2.1 (ξ x.2.1) = koszulSign i j • form (ξ x.2.1) y.2.1 :=
    (isSuperSymmForm_iff.mp hSymm_B) i j _ _ (by simpa using hAdm.hom_ξ.map_mem hx2) hy2
  simp only [doubleExtForm_apply, evenDoubleExtMul_apply, koszulSign_zero_left, one_smul,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, smul_add]
  rw [hDskew, hb₀_y, hξ_xy, ((isLeftMulSkew_iff ℬ).mp hSkew_B) i j _ _ hx2 hy2 z.2.1]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp; ring
  · simp; ring
  · simp; ring
  · simp [hx1 (by decide), hy1 (by decide)]; ring

/-- Theorem `\ref{double-ex1}` (L2019): even double extension of an even pseudo-Euclidean Novikov
superalgebra. -/
theorem theorem_double_ex1 [CharZero K] {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ 0 form mul)
    (hAdm : IsEvenAdmissible ℬ form mul D ξ b₀) :
    IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 0 0) 0 (doubleExtForm form 0 0)
      (evenDoubleExtMul form mul D ξ b₀) :=
  isPseudoEuclideanNovikovSuper_evenDoubleExt hPN hAdm

/-- Remark `\ref{TT}`, Part 1 (L2080): nilpotency of the even double extension implies nilpotency
of `B`. -/
theorem remark_TT_nilpotent_of_evenDoubleExt {form : LinearMap.BilinForm K B}
    {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hNil : IsNilpotentSuper (evenDoubleExtMul form mul D ξ b₀)) : IsNilpotentSuper mul :=
  isNilpotentSuper_of_doubleExt_nilpotent (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) hNil

/-- Remark `\ref{TT}`, Part 2 (L2084–2099): on a trivial even pseudo-Euclidean superalgebra with a
non-nilpotent even `form`-skew `D`, `(D, 0, 0)` is even admissible, `(L_d^•)^n u = D^n u`, and
neither the even double extension nor its supercommutator algebra `A⁻` is nilpotent. -/
theorem remark_TT_not_nilpotent_of_evenDoubleExt {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {D : B →ₗ[K] B}
    (hD : IsSuperSkewEnd ℬ form 0 D) (hNonNil : ∀ n : ℕ, D ^ n ≠ 0) :
    let _ := decompositionDoubleExtGrading ℬ 0 0
    IsEvenAdmissible ℬ form 0 D 0 0 ∧
      (∀ n : ℕ, ∀ u : B,
        (leftMul (evenDoubleExtMul form 0 D 0 0) doubleExtD ^ n) (doubleExtInlB u) =
          doubleExtInlB ((D ^ n) u)) ∧
      ¬ IsNilpotentSuper (evenDoubleExtMul form 0 D 0 0) ∧
      ¬ IsLeftNilpotentSuper
          (unnormSuperComm (doubleExtGrading ℬ 0 0) (evenDoubleExtMul form 0 D 0 0)) := by
  let _ := decompositionDoubleExtGrading ℬ 0 0
  have hAdm : IsEvenAdmissible ℬ form 0 D 0 0 :=
    { skew_D := hD, hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _
      b₀_mem := zero_mem _, ξ_mul := fun _ _ ↦ rfl, mul_ξ_left := fun _ _ ↦ rfl
      mul_D_left := fun _ _ ↦ rfl, mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp
      D_mul := fun _ _ ↦ by simp, D_comp_ξ := fun _ ↦ by simp
      ξ_sq := rfl, ξ_comp_D := rfl, leftMul_b₀ := fun _ ↦ rfl, ξ_b₀ := rfl }
  have hpow : ∀ n u, (leftMul (evenDoubleExtMul form 0 D 0 0) doubleExtD ^ n) (doubleExtInlB u) =
      doubleExtInlB ((D ^ n) u) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro u; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp,
        leftMul_apply, evenDoubleExtMul_d_inlB]; ext <;> simp
  have hmem : ∀ n u, (leftMul (evenDoubleExtMul form 0 D 0 0) doubleExtD ^ n) (doubleExtInlB u) ∈
      nilpotentSeries (evenDoubleExtMul form 0 D 0 0) (n + 1) := fun n ↦ by
    induction n with
    | zero => intro _; rw [nilpotentSeries_one]; trivial
    | succ n ih =>
      intro u; rw [pow_succ', mul_apply_eq_comp, leftMul_apply, nilpotentSeries_add_two]
      exact Submodule.mem_iSup_of_mem ⟨0, Nat.zero_lt_succ n⟩
        (mul_mem_mulSubmodule (S := nilpotentSeries _ 1) (T := nilpotentSeries _ (n + 1))
          (by rw [nilpotentSeries_one]; trivial) (ih u))
  have hcomm_mem : ∀ n u, doubleExtInlB ((D ^ n) u) ∈
      leftLowerSeries (unnormSuperComm (doubleExtGrading ℬ 0 0) (evenDoubleExtMul form 0 D 0 0))
        n := fun n ↦ by
    induction n with
    | zero => intro _; rw [leftLowerSeries_zero]; trivial
    | succ n ih =>
      intro u; rw [pow_succ', mul_apply_eq_comp, leftLowerSeries_succ]
      have hsc : unnormSuperComm (doubleExtGrading ℬ 0 0) (evenDoubleExtMul form 0 D 0 0)
          doubleExtD (doubleExtInlB ((D ^ n) u)) = doubleExtInlB (D ((D ^ n) u)) := by
        rw [unnormSuperComm_apply,
          proj_of_mem_same (doubleExtGrading ℬ 0 0) (doubleExtD_mem ℬ 0 0),
          proj_of_mem_ne (doubleExtGrading ℬ 0 0) (doubleExtD_mem ℬ 0 0) (by decide)]
        ext <;> simp
      rw [← hsc]; exact mul_mem_mulSubmodule trivial (ih u)
  refine ⟨hAdm, hpow, fun hNil ↦ ?_, fun hLie ↦ ?_⟩
  · rcases isNilpotentSuper_iff.mp hNil with ⟨n, hn, hbot⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    apply hNonNil m; ext u
    have hm := hmem m u; rw [hpow m u, hbot, Submodule.mem_bot] at hm
    simpa using congrArg (fun x : K × B × K ↦ x.2.1) hm
  · rcases isLeftNilpotentSuper_iff.mp hLie with ⟨n, hbot⟩
    apply hNonNil n; ext u
    have hm := hcomm_mem n u; rw [hbot, Submodule.mem_bot] at hm
    simpa using congrArg (fun x : K × B × K ↦ x.2.1) hm

end EvenDoubleExt

/-! ### Odd double extensions (Section 4.3.2 and unified odd-extension engine) -/

section OddDoubleExtEven

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B]

/-- Central-extension cocycle `μ(u, v) = -(-1)^|v| ⟨ξ u, v⟩_B = -⟨ξ u, σ(v)⟩_B` for odd double
extensions (used in Lemmas `\ref{Lemma3}` and `\ref{Lemma5}`). -/
def oddCentralForm (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) : LinearMap.BilinForm K B :=
  doubleExtCentralForm ℬ 1 form ξ
theorem oddCentralForm_def (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) :
    oddCentralForm ℬ form ξ = doubleExtCentralForm ℬ 1 form ξ := by rfl
@[simp] theorem oddCentralForm_apply (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) (u v : B) :
    oddCentralForm ℬ form ξ u v = -form (ξ u) (parityInvolution ℬ v) := by
  rw [oddCentralForm_def, doubleExtCentralForm_apply, parityTwist_one]

/-- Evaluation of `oddCentralForm` on a homogeneous second argument `v ∈ ℬ j`. -/
theorem oddCentralForm_apply_of_mem (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) {j : ZMod 2} {v : B} (hv : v ∈ ℬ j)
    (u : B) : oddCentralForm ℬ form ξ u v = -(koszulSign j 1 • form (ξ u) v) :=
  doubleExtCentralForm_apply_of_mem ℬ 1 form ξ hv u

/-- Lemma `\ref{Lemma3}` (L2151): odd central extension of an even pseudo-Euclidean Novikov
superalgebra. -/
theorem lemma3_oddCentralExt_iff [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B}
    {ξ : B →ₗ[K] B} (hPN : IsPseudoEuclideanNovikovSuper ℬ 0 form mul)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1) :
    (IsLeftLeibnizSuper (centralExtGrading ℬ 1) (centralExtMul mul (oddCentralForm ℬ form ξ)) ∧
      IsLSuper (centralExtGrading ℬ 1) (centralExtMul mul (oddCentralForm ℬ form ξ))) ↔
      ((∀ u v : B, ξ (mul u v) = 0) ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : B⦄, u ∈ ℬ i → v ∈ ℬ j →
          mul u (ξ v) = koszulSign i j • mul v (ξ u)) := by
  rw [oddCentralForm_def]
  simpa [zero_add] using doubleExtCentral_isLeftLeibniz_and_isL_iff hPN hξ

/-- Odd admissibility of `(D, ξ, b₀, c₀)` on an even pseudo-Euclidean Novikov superalgebra
(repaired System `\eqref{eq:claim4}` and Definition L3582): includes the repaired Koszul sign
`D(u • v) = (-1)^|u| u • D(v)` and `b₀ ∈ ker ξ*` (`∀ u, form (ξ u) b₀ = 0`). -/
structure IsOddAdmissibleEven (ℬ : ZMod 2 → Submodule K B) (form : LinearMap.BilinForm K B)
    (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B) : Prop where
  /-- `D` is odd and `form`-antisymmetric. -/
  skew_D : IsSuperSkewEnd ℬ form 1 D
  /-- `ξ` is odd. -/
  hom_ξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1
  /-- `b₀` is even. -/
  b₀_mem : b₀ ∈ ℬ 0
  /-- `c₀` is even. -/
  c₀_mem : c₀ ∈ ℬ 0
  /-- `ξ(u • v) = 0`. -/
  ξ_mul : ∀ u v : B, ξ (mul u v) = 0
  /-- `ξ(u) • v = 0`. -/
  mul_ξ_left : ∀ u v : B, mul (ξ u) v = 0
  /-- `D(u) • v = 0`. -/
  mul_D_left : ∀ u v : B, mul (D u) v = 0
  /-- `u • ξ(v) = (-1)^(|u||v|) v • ξ(u)`. -/
  mul_ξ_comm : ∀ ⦃i j : ZMod 2⦄ ⦃u v : B⦄, u ∈ ℬ i → v ∈ ℬ j →
    mul u (ξ v) = koszulSign i j • mul v (ξ u)
  /-- Repaired derivation identity `D(u • v) = (-1)^|u| u • D(v)`. -/
  D_mul : ∀ ⦃i : ZMod 2⦄ ⦃u : B⦄, u ∈ ℬ i → ∀ v : B, D (mul u v) = koszulSign i 1 • mul u (D v)
  /-- `D(ξ(u)) = (-1)^|u| u • b₀`. -/
  D_comp_ξ : ∀ ⦃i : ZMod 2⦄ ⦃u : B⦄, u ∈ ℬ i → D (ξ u) = koszulSign i 1 • mul u b₀
  /-- `ξ² = 0`. -/
  ξ_sq : ξ.comp ξ = 0
  /-- `⟨ξ u, ξ v⟩_B = 0` (equivalently `ξ* ∘ ξ = 0`). -/
  form_ξ_ξ : ∀ u v : B, form (ξ u) (ξ v) = 0
  /-- `ξ ∘ D = 0`. -/
  ξ_comp_D : ξ.comp D = 0
  /-- `D² = 0`. -/
  D_sq : D.comp D = 0
  /-- `L^•_{b₀} = 0`. -/
  leftMul_b₀ : ∀ v : B, mul b₀ v = 0
  /-- `R^•_{c₀} = 0`. -/
  rightMul_c₀ : ∀ u : B, mul u c₀ = 0
  /-- `b₀ ∈ ker ξ`. -/
  ξ_b₀ : ξ b₀ = 0
  /-- Repaired condition `b₀ ∈ ker ξ*` (`⟨ξ u, b₀⟩_B = 0`). -/
  form_ξ_b₀ : ∀ u : B, form (ξ u) b₀ = 0
  /-- `b₀ ∈ ker D`. -/
  D_b₀ : D b₀ = 0
  /-- `c₀ ∈ ker ξ*` (`⟨ξ u, c₀⟩_B = 0`). -/
  form_ξ_c₀ : ∀ u : B, form (ξ u) c₀ = 0
  /-- `c₀ ∈ ker D`. -/
  D_c₀ : D c₀ = 0
  /-- `⟨b₀, c₀⟩_B = 0`. -/
  form_b₀_c₀ : form b₀ c₀ = 0
  /-- `⟨b₀, b₀⟩_B = 0`. -/
  form_b₀_b₀ : form b₀ b₀ = 0

/-- Unified odd-extension map `D̃_p(u + α e) = D u + (-1)^(p + 1) ⟨b₀, u⟩_B e`, giving
`Eq. \eqref{eq:double-tilde1}` at `p = 0` and `Eq. \eqref{eq:double-tilde2}` at `p = 1`. -/
def oddDoubleExtTildeD (p : ZMod 2) (form : LinearMap.BilinForm K B) (D : B →ₗ[K] B) (b₀ : B) :
    (B × K) →ₗ[K] (B × K) where
  toFun x := (D x.1, koszulSign 1 (p + 1) • form b₀ x.1)
  map_add' _ _ := Prod.ext (map_add _ _ _) (by simp [smul_add])
  map_smul' r x := Prod.ext (map_smul _ _ _) (by
    rcases Int.units_eq_one_or (koszulSign 1 (p + 1)) with h | h <;> simp [h])
@[simp] theorem oddDoubleExtTildeD_apply (p : ZMod 2) (form : LinearMap.BilinForm K B)
    (D : B →ₗ[K] B) (b₀ : B) (x : B × K) :
    oddDoubleExtTildeD p form D b₀ x = (D x.1, koszulSign 1 (p + 1) • form b₀ x.1) := by rfl

/-- Extended odd map `D̃(u + α e) = D u - ⟨b₀, u⟩_B e` (`Eq. \eqref{eq:double-tilde1}`). -/
def oddDoubleExtEvenTildeD (form : LinearMap.BilinForm K B) (D : B →ₗ[K] B) (b₀ : B) :
    (B × K) →ₗ[K] (B × K) := prodLift D (-(form b₀))
@[simp] theorem oddDoubleExtEvenTildeD_apply (form : LinearMap.BilinForm K B) (D : B →ₗ[K] B)
    (b₀ : B) (x : B × K) : oddDoubleExtEvenTildeD form D b₀ x = (D x.1, -form b₀ x.1) := by rfl

/-- Extended odd map `ξ̃(u + α e) = ξ u + ⟨c₀, u⟩_B e` (`Eq. \eqref{eq:double-tilde1}`). -/
def oddDoubleExtEvenTildeXi (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) (c₀ : B) :
    (B × K) →ₗ[K] (B × K) := prodLift ξ (form c₀)
@[simp] theorem oddDoubleExtEvenTildeXi_apply (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B)
    (c₀ : B) (x : B × K) : oddDoubleExtEvenTildeXi form ξ c₀ x = (ξ x.1, form c₀ x.1) := by rfl

private lemma oddDoubleExtSemiDirect_mp [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p : ZMod 2} {form : LinearMap.BilinForm K B}
    {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B} (lam : K)
    (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul) (hD : IsSuperSkewEnd ℬ form 1 D)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1) (hb₀ : b₀ ∈ ℬ 0) (hc₀ : c₀ ∈ ℬ 0)
    (hc : IsAlmostSemiDirectContext (centralExtGrading ℬ (p + 1)) 1
      (centralExtMul mul (oddCentralForm ℬ form ξ))
      (oddDoubleExtTildeD p form D b₀) (oddDoubleExtEvenTildeXi form ξ c₀) (b₀, lam) 0) :
    IsOddAdmissibleEven ℬ form mul D ξ b₀ c₀ := by
  have ⟨hPE, _, _⟩ := (isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN
  have ⟨hH, hSymm, hNd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hH' := isHomogeneousForm_iff.mp hH
  have hSymm' := isSuperSymmForm_iff.mp hSymm
  have ⟨_, hD'⟩ := isSuperSkewEnd_iff.mp hD
  have hDskew_even : ∀ {z : B}, z ∈ ℬ 0 → ∀ u : B, form z (D u) = -form (D z) u := fun hz u ↦ by
    have h := hD' 0 _ hz u; simp only [koszulSign_zero_right, one_smul] at h; rw [h, neg_neg]
  have hform_ξ_ξ : ∀ u v : B, form (ξ u) (ξ v) = 0 := fun u v ↦ by
    have hhom : ∀ {i j : ZMod 2} {a b : B}, a ∈ ℬ i → b ∈ ℬ j → form (ξ a) (ξ b) = 0 := by
      intro i j a b ha hb
      have h := congrArg Prod.snd (hc.mul_ξ_comm (u := (a, 0)) (v := (b, 0))
        (mem_centralExtGrading_iff.mpr ⟨ha, fun _ ↦ rfl⟩)
        (mem_centralExtGrading_iff.mpr ⟨hb, fun _ ↦ rfl⟩))
      simp only [centralExtMul_apply, oddDoubleExtEvenTildeXi_apply, Prod.smul_snd] at h
      rw [oddCentralForm_apply_of_mem ℬ form ξ (hξ.map_mem hb) a,
        oddCentralForm_apply_of_mem ℬ form ξ (hξ.map_mem ha) b,
        hSymm' _ _ _ _ (hξ.map_mem ha) (hξ.map_mem hb), smul_neg, smul_smul, smul_smul] at h
      have hs : koszulSign i j * koszulSign (i + 1) 1 * koszulSign (i + 1) (j + 1) =
          -koszulSign (j + 1) 1 := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
      rw [hs, Units.neg_smul, neg_neg] at h
      rcases Int.units_eq_one_or (koszulSign (j + 1) 1) with hs' | hs'
      · rw [hs', one_smul] at h; exact eq_zero_of_eq_neg_even (neg_eq_iff_eq_neg.mp h)
      · rw [hs', Units.neg_smul, one_smul, neg_neg] at h; exact eq_zero_of_eq_neg_even h
    rw [← proj_zero_add_proj_one ℬ u, ← proj_zero_add_proj_one ℬ v]
    simp only [map_add, LinearMap.add_apply, hhom (proj_mem ℬ _ _) (proj_mem ℬ _ _), add_zero]
  have hform_ξ_b₀ : ∀ u : B, form (ξ u) b₀ = 0 := fun u ↦ by
    have hc1 : ∀ i : ZMod 2, form (ξ (proj ℬ i u)) b₀ = 0 := fun i ↦ by
      by_cases hip : (i + 1) + 0 = p
      · have hi : i = p + 1 := by
          rcases eq_zero_or_eq_one i with rfl | rfl <;>
            rcases eq_zero_or_eq_one p with rfl | rfl <;> first | rfl | exact absurd hip (by decide)
        have h := congrArg Prod.snd (hc.D_comp_ξ (i := p + 1) (u := (proj ℬ (p + 1) u, 0))
          (mem_centralExtGrading_iff.mpr ⟨proj_mem ℬ (p + 1) u, fun _ ↦ rfl⟩))
        simp only [oddDoubleExtTildeD_apply, oddDoubleExtEvenTildeXi_apply,
          centralExtMul_apply, Prod.smul_snd] at h
        rw [oddCentralForm_apply_of_mem ℬ form ξ hb₀, koszulSign_zero_left, one_smul,
          doubleExt_form_even_symm hSymm hb₀, koszulSign_comm (p + 1) 1, smul_neg] at h
        rw [hi]; rcases Int.units_eq_one_or (koszulSign 1 (p + 1)) with hs | hs
        · rw [hs, one_smul] at h; exact eq_zero_of_eq_neg_even h
        · rw [hs, Units.neg_smul, one_smul, neg_neg] at h
          exact eq_zero_of_eq_neg_even (neg_eq_iff_eq_neg.mp h)
      · exact hH' (i + 1) 0 _ _ (hξ.map_mem (proj_mem ℬ i u)) hb₀ hip
    rw [← proj_zero_add_proj_one ℬ u, map_add, map_add, LinearMap.add_apply, hc1 0, hc1 1, add_zero]
  refine
    { skew_D := hD, hom_ξ := hξ, b₀_mem := hb₀, c₀_mem := hc₀
      ξ_mul := fun u v ↦ by simpa using congrArg Prod.fst (hc.ξ_mul (u, 0) (v, 0))
      mul_ξ_left := fun u v ↦ by simpa using congrArg Prod.fst (hc.mul_ξ_left (u, 0) (v, 0))
      mul_D_left := fun u v ↦ by simpa using congrArg Prod.fst (hc.mul_D_left (u, 0) (v, 0))
      mul_ξ_comm := fun i j u v hu hv ↦ by
        simpa using congrArg Prod.fst (hc.mul_ξ_comm (u := (u, 0)) (v := (v, 0))
          (mem_centralExtGrading_iff.mpr ⟨hu, fun _ ↦ rfl⟩)
          (mem_centralExtGrading_iff.mpr ⟨hv, fun _ ↦ rfl⟩))
      D_mul := fun i u hu v ↦ by
        simpa using congrArg Prod.fst (hc.D_mul (u := (u, 0))
          (mem_centralExtGrading_iff.mpr ⟨hu, fun _ ↦ rfl⟩) (v, 0))
      D_comp_ξ := fun i u hu ↦ by
        simpa using congrArg Prod.fst (hc.D_comp_ξ (u := (u, 0))
          (mem_centralExtGrading_iff.mpr ⟨hu, fun _ ↦ rfl⟩))
      ξ_sq := LinearMap.ext fun u ↦ congrArg Prod.fst (LinearMap.congr_fun hc.ξ_sq (u, 0))
      form_ξ_ξ := hform_ξ_ξ
      ξ_comp_D := LinearMap.ext fun u ↦ congrArg Prod.fst (LinearMap.congr_fun hc.ξ_comp_D (u, 0))
      D_sq := LinearMap.ext fun u ↦
        congrArg Prod.fst (LinearMap.congr_fun (hc.D_sq_of_odd rfl) (u, 0))
      leftMul_b₀ := fun v ↦ by simpa using congrArg Prod.fst (hc.leftMul_b₀ (v, 0))
      rightMul_c₀ := fun u ↦ hNd.1 _ fun v ↦ by
        have h := congrArg Prod.snd (hc.ξ_mul (u, 0) (v, 0))
        simp only [oddDoubleExtEvenTildeXi_apply, centralExtMul_apply, Prod.snd_zero] at h
        rwa [doubleExt_form_even_mul hPN hc₀, neg_eq_zero] at h
      ξ_b₀ := congrArg Prod.fst hc.ξ_b₀, form_ξ_b₀ := hform_ξ_b₀
      D_b₀ := congrArg Prod.fst (hc.D_b₀_of_odd rfl)
      form_ξ_c₀ := fun u ↦ by
        have h := congrArg Prod.snd (LinearMap.congr_fun hc.ξ_sq (u, 0))
        simp only [LinearMap.comp_apply, oddDoubleExtEvenTildeXi_apply, LinearMap.zero_apply,
          Prod.snd_zero] at h
        rwa [← doubleExt_form_even_symm hSymm hc₀]
      D_c₀ := hNd.1 _ fun u ↦ by
        have h := congrArg Prod.snd (LinearMap.congr_fun hc.ξ_comp_D (u, 0))
        simp only [LinearMap.comp_apply, oddDoubleExtEvenTildeXi_apply, oddDoubleExtTildeD_apply,
          LinearMap.zero_apply, Prod.snd_zero] at h
        rwa [hDskew_even hc₀, neg_eq_zero] at h
      form_b₀_c₀ := by
        have h := congrArg Prod.snd hc.ξ_b₀
        simp only [oddDoubleExtEvenTildeXi_apply, Prod.snd_zero] at h
        rwa [doubleExt_form_even_symm hSymm hc₀] at h
      form_b₀_b₀ := by
        have h := congrArg Prod.snd (hc.D_b₀_of_odd rfl)
        simp only [oddDoubleExtTildeD_apply, Prod.snd_zero] at h
        rcases Int.units_eq_one_or (koszulSign 1 (p + 1)) with hs | hs
        · rwa [hs, one_smul] at h
        · rwa [hs, Units.neg_smul, one_smul, neg_eq_zero] at h }

private lemma oddDoubleExtSemiDirect_mpr {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p : ZMod 2} {form : LinearMap.BilinForm K B}
    {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B} (lam : K)
    (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul) (hD : IsSuperSkewEnd ℬ form 1 D)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1) (hb₀ : b₀ ∈ ℬ 0) (hc₀ : c₀ ∈ ℬ 0)
    (ha : IsOddAdmissibleEven ℬ form mul D ξ b₀ c₀) :
    IsAlmostSemiDirectContext (centralExtGrading ℬ (p + 1)) 1
      (centralExtMul mul (oddCentralForm ℬ form ξ))
      (oddDoubleExtTildeD p form D b₀) (oddDoubleExtEvenTildeXi form ξ c₀) (b₀, lam) 0 := by
  have ⟨hPE, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN
  have ⟨hH, hSymm, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hH' := isHomogeneousForm_iff.mp hH
  have hhomB := ((isLeftSymmSuper_iff ℬ).mp ((isNovikovSuper_iff ℬ).mp hNov).1).1
  have ⟨hDhom, hD'⟩ := isSuperSkewEnd_iff.mp hD
  have hDskew_even : ∀ {z : B}, z ∈ ℬ 0 → ∀ u : B, form z (D u) = -form (D z) u := fun hz u ↦ by
    have h := hD' 0 _ hz u; simp only [koszulSign_zero_right, one_smul] at h; rw [h, neg_neg]
  have hξ2 : ∀ u, ξ (ξ u) = 0 := fun u ↦ LinearMap.congr_fun ha.ξ_sq u
  have hξD : ∀ u, ξ (D u) = 0 := fun u ↦ LinearMap.congr_fun ha.ξ_comp_D u
  have hD2 : ∀ u, D (D u) = 0 := fun u ↦ LinearMap.congr_fun ha.D_sq u
  have hDmul_snd : ∀ {i : ZMod 2} {x : B}, x ∈ ℬ i → ∀ y : B,
      koszulSign 1 (p + 1) • form b₀ (mul x y) =
        koszulSign i 1 • oddCentralForm ℬ form ξ x (D y) := fun {i x} hx y ↦ by
    rw [← proj_zero_add_proj_one ℬ y, map_add, map_add, map_add, map_add, smul_add, smul_add]
    have hcell : ∀ j : ZMod 2, koszulSign 1 (p + 1) • form b₀ (mul x (proj ℬ j y)) =
        koszulSign i 1 • oddCentralForm ℬ form ξ x (D (proj ℬ j y)) := fun j ↦ by
      rw [doubleExt_form_even_mul hPN hb₀, smul_neg,
        oddCentralForm_apply_of_mem ℬ form ξ (hDhom.map_mem (proj_mem ℬ j y))]
      have hDsk := congrArg (fun a ↦ -(koszulSign 1 (i + 1) • a))
        (hD' (i + 1) _ (hξ.map_mem hx) (proj ℬ j y))
      simp only [smul_neg, neg_neg, smul_smul, koszulSign_mul_self, one_smul] at hDsk
      rw [← hDsk, ha.D_comp_ξ hx, map_units_smul_even, LinearMap.smul_apply]
      simp only [smul_neg, neg_neg, smul_smul]
      by_cases hij : i + j = p
      · have hs : koszulSign i 1 * (koszulSign (j + 1) 1 *
            (koszulSign 1 (i + 1) * koszulSign i 1)) = -koszulSign 1 (p + 1) := by
          rcases eq_zero_or_eq_one p with rfl | rfl <;>
            rcases eq_zero_or_eq_one i with rfl | rfl <;>
            rcases eq_zero_or_eq_one j with rfl | rfl <;>
            first | decide | exact absurd hij (by decide)
        rw [hs, Units.neg_smul]
      · rw [hH' i j _ _ (by simpa using hhomB hx hb₀) (proj_mem ℬ j y) hij,
          smul_zero, neg_zero, smul_zero]
    rw [hcell 0, hcell 1]
  refine
    { ξ_mul := fun x y ↦ Prod.ext (by simpa using ha.ξ_mul x.1 y.1)
        (by simp [doubleExt_form_even_mul hPN hc₀, ha.rightMul_c₀])
      mul_ξ_left := fun x y ↦ Prod.ext (by simpa using ha.mul_ξ_left x.1 y.1) (by simp [hξ2])
      mul_D_left := fun x y ↦ Prod.ext (by simpa using ha.mul_D_left x.1 y.1) (by simp [hξD])
      mul_ξ_comm := fun i j x y hx hy ↦
        Prod.ext
          (by
            simpa using ha.mul_ξ_comm (mem_centralExtGrading_iff.mp hx).1
              (mem_centralExtGrading_iff.mp hy).1)
          (by
            have hx1 := (mem_centralExtGrading_iff.mp hx).1
            have hy1 := (mem_centralExtGrading_iff.mp hy).1
            simp only [centralExtMul_apply, oddDoubleExtEvenTildeXi_apply, Prod.smul_snd]
            rw [oddCentralForm_apply_of_mem ℬ form ξ (hξ.map_mem hy1),
              oddCentralForm_apply_of_mem ℬ form ξ (hξ.map_mem hx1),
              ha.form_ξ_ξ, ha.form_ξ_ξ]; simp)
      leftMul_b₀ := fun y ↦ Prod.ext (by simpa using ha.leftMul_b₀ y.1) (by simp [ha.ξ_b₀])
      D_comp_ξ := fun i x hx ↦
        Prod.ext (by simpa using ha.D_comp_ξ (mem_centralExtGrading_iff.mp hx).1) (by
          simp only [oddDoubleExtTildeD_apply, oddDoubleExtEvenTildeXi_apply, centralExtMul_apply,
            Prod.smul_snd]
          rw [oddCentralForm_apply_of_mem ℬ form ξ hb₀, doubleExt_form_even_symm hSymm hb₀,
            ha.form_ξ_b₀]; simp)
      D_mul := fun i x hx y ↦
        Prod.ext (by simpa using ha.D_mul (mem_centralExtGrading_iff.mp hx).1 y.1)
          (by simpa using hDmul_snd (mem_centralExtGrading_iff.mp hx).1 y.1)
      lam_eq_zero := rfl
      ξ_b₀ := Prod.ext ha.ξ_b₀ (by simp [doubleExt_form_even_symm hSymm hc₀, ha.form_b₀_c₀])
      D_b₀_of_odd := fun _ ↦ Prod.ext ha.D_b₀ (by simp [ha.form_b₀_b₀])
      ξ_sq := LinearMap.ext fun x ↦ Prod.ext (hξ2 x.1)
        (by simp [doubleExt_form_even_symm hSymm hc₀, ha.form_ξ_c₀])
      ξ_comp_D := LinearMap.ext fun x ↦ Prod.ext (hξD x.1) (by simp [hDskew_even hc₀, ha.D_c₀])
      D_sq_of_odd := fun _ ↦ LinearMap.ext fun x ↦ Prod.ext (hD2 x.1)
        (by simp [hDskew_even hb₀, ha.D_b₀]) }

/-- Unified repaired characterization covering both Lemma `\ref{Lemma4}` (`p = 0, lam = 0`) and
Lemma `\ref{Lemma6}` (`p = 1`, arbitrary `lam : K`). -/
theorem oddDoubleExtSemiDirect_iff [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p : ZMod 2} {form : LinearMap.BilinForm K B}
    {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B} (lam : K)
    (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul) (hD : IsSuperSkewEnd ℬ form 1 D)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1) (hb₀ : b₀ ∈ ℬ 0) (hc₀ : c₀ ∈ ℬ 0) :
    IsAlmostSemiDirectContext (centralExtGrading ℬ (p + 1)) 1
      (centralExtMul mul (oddCentralForm ℬ form ξ))
      (oddDoubleExtTildeD p form D b₀) (oddDoubleExtEvenTildeXi form ξ c₀) (b₀, lam) 0 ↔
      IsOddAdmissibleEven ℬ form mul D ξ b₀ c₀ :=
  ⟨oddDoubleExtSemiDirect_mp lam hPN hD hξ hb₀ hc₀,
   oddDoubleExtSemiDirect_mpr lam hPN hD hξ hb₀ hc₀⟩

/-- Repaired Lemma `\ref{Lemma4}` (L2177): `(K d, B ⊕ K e, D̃, ξ̃, b₀)` (`|d| = |e| = 1`, `B` even)
is an almost semi-direct product context iff `(D, ξ, b₀, c₀)` satisfies `IsOddAdmissibleEven`. -/
theorem lemma4_oddSemiDirectEven_iff [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B}
    {D ξ : B →ₗ[K] B} {b₀ c₀ : B} (hPN : IsPseudoEuclideanNovikovSuper ℬ 0 form mul)
    (hD : IsSuperSkewEnd ℬ form 1 D) (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1)
    (hb₀ : b₀ ∈ ℬ 0) (hc₀ : c₀ ∈ ℬ 0) :
    IsAlmostSemiDirectContext (centralExtGrading ℬ 1) 1
      (centralExtMul mul (oddCentralForm ℬ form ξ))
      (oddDoubleExtEvenTildeD form D b₀) (oddDoubleExtEvenTildeXi form ξ c₀) (b₀, 0) 0 ↔
      IsOddAdmissibleEven ℬ form mul D ξ b₀ c₀ := by
  have heq : oddDoubleExtEvenTildeD form D b₀ = oddDoubleExtTildeD 0 form D b₀ := by ext x <;> simp
  simpa [heq, zero_add] using oddDoubleExtSemiDirect_iff 0 hPN hD hξ hb₀ hc₀

/-- Unified theorem covering both Theorem `\ref{double-ex2}` (`p = 0, lam = 0`) and Theorem
`\ref{double-ex4}` (`p = 1`, arbitrary `lam : K`). -/
theorem isPseudoEuclideanNovikovSuper_oddDoubleExt [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p : ZMod 2} {form : LinearMap.BilinForm K B}
    {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B} (lam : K) (hlam : p = 0 → lam = 0)
    (hPN : IsPseudoEuclideanNovikovSuper ℬ p form mul)
    (hAdm : IsOddAdmissibleEven ℬ form mul D ξ b₀ c₀) :
    IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 (p + 1)) p (doubleExtForm form 1 (p + 1))
      (almostSemiDirectMul (centralExtMul mul (oddCentralForm ℬ form ξ))
        (oddDoubleExtTildeD p form D b₀) (oddDoubleExtEvenTildeXi form ξ c₀) (b₀, lam) 0) := by
  have ⟨hPE_B, _, hSkew_B⟩ := (isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN
  have ⟨hH_B, hSymm_B, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE_B
  have hH' := isHomogeneousForm_iff.mp hH_B
  have hSymm' := isSuperSymmForm_iff.mp hSymm_B
  have ⟨hDhom, hD'⟩ := isSuperSkewEnd_iff.mp hAdm.skew_D
  have hp1 : (1 : ZMod 2) + (p + 1) = p := by rcases eq_zero_or_eq_one p with rfl | rfl <;> decide
  have hPE : IsPseudoEuclideanSuperspace (doubleExtGrading ℬ 1 (p + 1)) p
      (doubleExtForm form 1 (p + 1)) := by
    have h := isPseudoEuclideanSuperspace_doubleExtForm (p_d := 1) (p_e := p + 1)
      (show IsPseudoEuclideanSuperspace ℬ (1 + (p + 1)) form by rwa [hp1])
    rwa [hp1] at h
  have hH : IsLeftLeibnizSuper (centralExtGrading ℬ (p + 1))
        (centralExtMul mul (oddCentralForm ℬ form ξ)) ∧
      IsLSuper (centralExtGrading ℬ (p + 1)) (centralExtMul mul (oddCentralForm ℬ form ξ)) := by
    rw [oddCentralForm_def]
    exact (doubleExtCentral_isLeftLeibniz_and_isL_iff hPN hAdm.hom_ξ).mpr
      ⟨hAdm.ξ_mul, hAdm.mul_ξ_comm⟩
  have hDtilde : TauCeti.LinearMap.IsHomogeneous (oddDoubleExtTildeD p form D b₀)
      (centralExtGrading ℬ (p + 1)) (centralExtGrading ℬ (p + 1)) 1 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx
    have hx1 := (mem_centralExtGrading_iff.mp hx).1
    refine mem_centralExtGrading_iff.mpr ⟨hDhom.map_mem hx1, fun hne ↦ ?_⟩
    have hne' : (0 : ZMod 2) + i ≠ p := fun h ↦ hne <| by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one p with rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
    simp [hH' 0 i _ _ hAdm.b₀_mem hx1 hne']
  have hξtilde : TauCeti.LinearMap.IsHomogeneous (oddDoubleExtEvenTildeXi form ξ c₀)
      (centralExtGrading ℬ (p + 1)) (centralExtGrading ℬ (p + 1)) 1 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx
    have hx1 := (mem_centralExtGrading_iff.mp hx).1
    refine mem_centralExtGrading_iff.mpr ⟨hAdm.hom_ξ.map_mem hx1, fun hne ↦ ?_⟩
    have hne' : (0 : ZMod 2) + i ≠ p := fun h ↦ hne <| by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one p with rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
    exact hH' 0 i _ _ hAdm.c₀_mem hx1 hne'
  let _ := decompositionCentralExtGrading ℬ (p + 1)
  let _ := decompositionAlmostSemiDirectGrading (centralExtGrading ℬ (p + 1)) 1
  have hb₀' : (b₀, lam) ∈ centralExtGrading ℬ (p + 1) 0 :=
    mem_centralExtGrading_iff.mpr ⟨hAdm.b₀_mem, fun hne ↦ hlam (by
      rcases eq_zero_or_eq_one p with rfl | rfl
      · rfl
      · exact absurd (by decide) hne)⟩
  have hSD := (almostSemiDirect_isLeftLeibniz_and_isL_iff hH.1 hH.2 hDtilde hξtilde hb₀'
    (fun _ ↦ rfl)).mpr ((oddDoubleExtSemiDirect_iff lam hPN hAdm.skew_D hAdm.hom_ξ hAdm.b₀_mem
      hAdm.c₀_mem).mpr hAdm)
  have hNov : IsNovikovSuper (doubleExtGrading ℬ 1 (p + 1))
      (almostSemiDirectMul (centralExtMul mul (oddCentralForm ℬ form ξ))
        (oddDoubleExtTildeD p form D b₀) (oddDoubleExtEvenTildeXi form ξ c₀) (b₀, lam) 0) := by
    rw [doubleExtGrading_def]
    exact doubleExt_isNovikovSuper_of_isLeftLeibniz_and_isL hSD.1 hSD.2
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨hPE, hNov,
    (isLeftMulSkew_iff _).mpr fun i j x y hx hy z ↦ ?_⟩
  have ⟨hx1, hx2, _⟩ := mem_doubleExtGrading_iff.mp hx
  have ⟨hy1, hy2, _⟩ := mem_doubleExtGrading_iff.mp hy
  have hξx_z : form (ξ x.2.1) z.2.1 =
      koszulSign 1 (p + 1) • koszulSign i 1 • form (ξ x.2.1) (parityInvolution ℬ z.2.1) := by
    rw [← proj_zero_add_proj_one ℬ z.2.1, map_add, map_add, map_add, smul_add, smul_add]
    have hc : ∀ k : ZMod 2, form (ξ x.2.1) (proj ℬ k z.2.1) =
        koszulSign 1 (p + 1) • koszulSign i 1 •
          form (ξ x.2.1) (parityInvolution ℬ (proj ℬ k z.2.1)) := fun k ↦ by
      rw [← parityTwist_one, parityTwist_apply_of_mem ℬ 1 (proj_mem ℬ k z.2.1),
        map_units_smul_even, smul_smul, smul_smul]
      by_cases hkp : (i + 1) + k = p
      · have hs : koszulSign 1 (p + 1) * koszulSign i 1 * koszulSign k 1 = 1 := by
          rcases eq_zero_or_eq_one p with rfl | rfl <;>
            rcases eq_zero_or_eq_one i with rfl | rfl <;>
            rcases eq_zero_or_eq_one k with rfl | rfl <;>
            first | decide | exact absurd hkp (by decide)
        rw [hs, one_smul]
      · rw [hH' _ _ _ _ (hAdm.hom_ξ.map_mem hx2) (proj_mem ℬ k z.2.1) hkp, smul_zero]
    rw [hc 0, hc 1]
  have hξ_xy : form y.2.1 (ξ x.2.1) =
      koszulSign i j • form (ξ x.2.1) (parityInvolution ℬ y.2.1) := by
    rw [hSymm' _ _ _ _ (hAdm.hom_ξ.map_mem hx2) hy2, ← parityTwist_one,
      parityTwist_apply_of_mem ℬ 1 hy2, map_units_smul_even, smul_smul]
    have hs : koszulSign (i + 1) j = koszulSign i j * koszulSign j 1 := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
    rw [hs]
  have hDsk := hD' j y.2.1 hy2 z.2.1
  have hmulsk := ((isLeftMulSkew_iff ℬ).mp hSkew_B) i j _ _ hx2 hy2 z.2.1
  have hb₀sym := doubleExt_form_even_symm hSymm_B hAdm.b₀_mem y.2.1
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  simp only [doubleExtForm_apply, almostSemiDirectMul_apply, centralExtMul_apply,
    oddDoubleExtTildeD_apply, oddDoubleExtEvenTildeXi_apply, oddCentralForm_apply,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, mul_zero, zero_mul, smul_eq_mul,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
  rw [hDsk, hξx_z, hξ_xy, hmulsk]
  rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [hx1 (by decide), hy1 (by decide)]; ring
  · simp [hx1 (by decide), hH' 0 1 _ _ hAdm.b₀_mem hy2 (by decide),
      hH' 1 0 _ _ hy2 hAdm.b₀_mem (by decide)]; ring
  · simp [hy1 (by decide), hH' 0 1 _ _ hAdm.c₀_mem hx2 (by decide), hb₀sym]; ring
  · simp [hlam rfl, hH' 0 1 _ _ hAdm.b₀_mem hy2 (by decide),
      hH' 1 0 _ _ hy2 hAdm.b₀_mem (by decide), hH' 0 1 _ _ hAdm.c₀_mem hx2 (by decide)]; ring
  · simp [hx1 (by decide), hy1 (by decide)]; ring
  · rw [h11]; simp [hx1 (by decide), hH' 0 0 _ _ hAdm.c₀_mem hx2 (by decide)]; ring
  · simp [hy1 (by decide), hH' 0 0 _ _ hAdm.b₀_mem hy2 (by decide),
      hH' 0 0 _ _ hy2 hAdm.b₀_mem (by decide)]; ring
  · rw [h11]; simp [hb₀sym]; ring

/-- Odd double-extension product (`Eq. \eqref{Produit2}`) on `K × B × K` for an even base `B`. -/
def oddDoubleExtEvenMul (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B) :
    (K × B × K) →ₗ[K] (K × B × K) →ₗ[K] (K × B × K) :=
  almostSemiDirectMul (centralExtMul mul (oddCentralForm ℬ form ξ))
    (oddDoubleExtEvenTildeD form D b₀) (oddDoubleExtEvenTildeXi form ξ c₀) (b₀, 0) 0

@[simp] theorem oddDoubleExtEvenMul_apply (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B)
    (x y : K × B × K) :
    oddDoubleExtEvenMul ℬ form mul D ξ b₀ c₀ x y =
      (0, (x.1 * y.1) • b₀ + x.1 • D y.2.1 + y.1 • ξ x.2.1 + mul x.2.1 y.2.1,
        -(x.1 * form b₀ y.2.1) + y.1 * form c₀ x.2.1 -
          form (ξ x.2.1) (parityInvolution ℬ y.2.1)) := by
  ext <;> simp [oddDoubleExtEvenMul, sub_eq_add_neg]

theorem oddDoubleExtEvenMul_e_left (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B)
    (x : K × B × K) : oddDoubleExtEvenMul ℬ form mul D ξ b₀ c₀ doubleExtE x = 0 := by ext <;> simp

theorem oddDoubleExtEvenMul_e_right (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B)
    (x : K × B × K) : oddDoubleExtEvenMul ℬ form mul D ξ b₀ c₀ x doubleExtE = 0 := by ext <;> simp

theorem oddDoubleExtEvenMul_d_d (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B) :
    oddDoubleExtEvenMul ℬ form mul D ξ b₀ c₀ doubleExtD doubleExtD = doubleExtInlB b₀ := by
  ext <;> simp

theorem oddDoubleExtEvenMul_d_inlB (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ u : B) :
    oddDoubleExtEvenMul ℬ form mul D ξ b₀ c₀ doubleExtD (doubleExtInlB u) =
      (0, D u, -form b₀ u) := by ext <;> simp

theorem oddDoubleExtEvenMul_inlB_d (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ u : B) :
    oddDoubleExtEvenMul ℬ form mul D ξ b₀ c₀ (doubleExtInlB u) doubleExtD =
      (0, ξ u, form c₀ u) := by ext <;> simp

/-- Repaired Theorem `\ref{double-ex2}` (L2257): odd double extension of an even pseudo-Euclidean
Novikov superalgebra. -/
theorem theorem_double_ex2 [CharZero K] {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ 0 form mul)
    (hAdm : IsOddAdmissibleEven ℬ form mul D ξ b₀ c₀) :
    IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 1) 0 (doubleExtForm form 1 1)
      (oddDoubleExtEvenMul ℬ form mul D ξ b₀ c₀) := by
  have hD : oddDoubleExtEvenTildeD form D b₀ = oddDoubleExtTildeD 0 form D b₀ := by ext x <;> simp
  have h01 : (0 : ZMod 2) + 1 = 1 := zero_add 1
  rw [oddDoubleExtEvenMul, hD, ← h01]
  exact isPseudoEuclideanNovikovSuper_oddDoubleExt 0 (fun _ ↦ rfl) hPN hAdm

/-- General nilpotency equivalence for odd double extensions (`|d| = 1`) with `L_d² = 0` and
`e ∈ N(A, •)`. Reused for both Proposition `\ref{nil-ex}` and Proposition `\ref{nil-ex2}`. -/
theorem oddDoubleExt_isNilpotentSuper_iff {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {p_e : ZMod 2} {mul : B →ₗ[K] B →ₗ[K] B}
    {extMul : (K × B × K) →ₗ[K] (K × B × K) →ₗ[K] (K × B × K)}
    (hL_B : IsLeftLeibnizSuper ℬ mul) (hLs_B : IsLSuper ℬ mul)
    (hL_A : IsLeftLeibnizSuper (doubleExtGrading ℬ 1 p_e) extMul)
    (hLs_A : IsLSuper (doubleExtGrading ℬ 1 p_e) extMul)
    (h1 : ∀ x y : K × B × K, (extMul x y).1 = 0)
    (hB : ∀ u v : B, ∀ r s : K, (extMul (0, u, r) (0, v, s)).2.1 = mul u v)
    (heL : ∀ x : K × B × K, extMul doubleExtE x = 0)
    (heR : ∀ x : K × B × K, extMul x doubleExtE = 0)
    (hdd : ∀ x : K × B × K, extMul doubleExtD (extMul doubleExtD x) = 0) :
    IsNilpotentSuper extMul ↔ IsNilpotentSuper mul := by
  let _ := decompositionDoubleExtGrading ℬ 1 p_e
  constructor
  · exact isNilpotentSuper_of_doubleExt_nilpotent h1 hB
  · intro hNil
    rcases isNilpotentSuper_iff.mp hNil with ⟨n, hn, hbot⟩
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [doubleExt_nilpotentSeries_eq_leftLowerSeries hL_B hLs_B N] at hbot
    let U : ℕ → Submodule K (K × B × K) := fun k ↦
      { carrier := {x | x.1 = 0 ∧ x.2.1 ∈ leftLowerSeries mul k}
        zero_mem' := ⟨rfl, zero_mem _⟩
        add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], add_mem hx.2 hy.2⟩
        smul_mem' := fun r _ hx ↦ ⟨by simp [hx.1], Submodule.smul_mem _ r hx.2⟩ }
    let F : ℕ → Submodule K (K × B × K)
      | 0 => ⊤
      | 1 => U 0
      | k + 2 => U (k + 1) ⊔ (U k).map (leftMul extMul doubleExtD)
    have hU_inl : ∀ k u x, x ∈ U k → extMul (doubleExtInlB u) x ∈ U (k + 1) := by
      intro k u x hx; refine ⟨h1 _ _, ?_⟩
      rw [show x = (0, x.2.1, x.2.2) from Prod.ext hx.1 rfl, doubleExtInlB_apply,
        hB u x.2.1 0 x.2.2, leftLowerSeries_succ]
      exact mul_mem_mulSubmodule trivial hx.2
    have hF_step : ∀ m : ℕ, mulSubmodule extMul ⊤ (F m) ≤ F (m + 1) := fun m ↦
      mulSubmodule_le_iff.mpr fun y _ z hz ↦ by
        rw [doubleExt_eq_add_d_inlB_e y, map_add, map_add, map_smul, map_smul, LinearMap.add_apply,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, heL, smul_zero, add_zero]
        rcases m with _ | _ | k
        · exact add_mem (Submodule.smul_mem _ _ ⟨h1 _ _, by rw [leftLowerSeries_zero]; trivial⟩)
            ⟨h1 _ _, by rw [leftLowerSeries_zero]; trivial⟩
        · exact add_mem (Submodule.smul_mem _ _
            (Submodule.mem_sup_right ⟨z, hz, leftMul_apply extMul doubleExtD z⟩))
            (Submodule.mem_sup_left (hU_inl 0 y.2.1 z hz))
        · rcases Submodule.mem_sup.mp hz with ⟨w₁, hw₁, w₂, ⟨x, hx, rfl⟩, rfl⟩
          have hDpart : extMul doubleExtD (w₁ + leftMul extMul doubleExtD x) ∈ F (k + 3) := by
            rw [map_add, leftMul_apply, hdd, add_zero]
            exact Submodule.mem_sup_right ⟨w₁, hw₁, leftMul_apply extMul doubleExtD w₁⟩
          have hBpart : extMul (doubleExtInlB y.2.1) (w₁ + leftMul extMul doubleExtD x) ∈
              F (k + 3) := by
            rw [map_add, leftMul_apply]
            refine add_mem (Submodule.mem_sup_left (hU_inl (k + 1) y.2.1 w₁ hw₁)) ?_
            rw [← proj_zero_add_proj_one ℬ y.2.1, map_add, map_add, LinearMap.add_apply]
            have hc : ∀ i : ZMod 2, extMul (doubleExtInlB (proj ℬ i y.2.1))
                (extMul doubleExtD x) ∈ (U (k + 1)).map (leftMul extMul doubleExtD) := fun i ↦ by
              rw [((isLSuper_iff _).mp hLs_A).2 i 1 _ _ (doubleExtInlB_mem (proj_mem ℬ i y.2.1))
                (doubleExtD_mem ℬ 1 p_e) x]
              have hm : extMul doubleExtD (extMul (doubleExtInlB (proj ℬ i y.2.1)) x) ∈
                  (U (k + 1)).map (leftMul extMul doubleExtD) :=
                ⟨_, hU_inl k (proj ℬ i y.2.1) x hx, leftMul_apply extMul doubleExtD _⟩
              rcases Int.units_eq_one_or (koszulSign i 1) with hs | hs
              · simpa [hs] using hm
              · simpa [hs] using neg_mem hm
            exact Submodule.mem_sup_right (add_mem (hc 0) (hc 1))
          exact add_mem (Submodule.smul_mem _ _ hDpart) hBpart
    have hle : ∀ m : ℕ, leftLowerSeries extMul m ≤ F m := fun m ↦ by
      induction m with
      | zero => rw [leftLowerSeries_zero]
      | succ m ih =>
        rw [leftLowerSeries_succ]
        exact le_trans (mulSubmodule_le_iff.mpr fun _ _ _ hy ↦ mul_mem_mulSubmodule trivial (ih hy))
          (hF_step m)
    have hUN : ∀ x ∈ U N, x = x.2.2 • doubleExtE := fun x hx ↦ by
      have hx2 : x.2.1 = 0 := (Submodule.mem_bot K).mp (hbot ▸ hx.2)
      ext <;> simp [hx.1, hx2]
    have hUN1 : ∀ x ∈ U (N + 1), x = x.2.2 • doubleExtE := fun x hx ↦ by
      have hsub : leftLowerSeries mul (N + 1) = ⊥ := by
        rw [leftLowerSeries_succ, hbot, ← le_bot_iff, mulSubmodule_le_iff]
        intro _ _ b hb; rw [Submodule.mem_bot] at hb; simp [hb]
      have hx2 : x.2.1 = 0 := (Submodule.mem_bot K).mp (hsub ▸ hx.2)
      ext <;> simp [hx.1, hx2]
    refine isNilpotentSuper_iff.mpr ⟨N + 4, by omega, ?_⟩
    rw [doubleExt_nilpotentSeries_eq_leftLowerSeries hL_A hLs_A (N + 3), leftLowerSeries_succ,
      ← le_bot_iff, mulSubmodule_le_iff]
    intro y _ z hz
    rcases Submodule.mem_sup.mp (hle (N + 2) hz) with ⟨z₁, hz₁, z₂, ⟨x, hx, rfl⟩, rfl⟩
    rw [hUN x hx, leftMul_apply, map_smul, heR, smul_zero, add_zero, hUN1 z₁ hz₁, map_smul,
      heR, smul_zero]
    exact zero_mem _

/-- Proposition `\ref{nil-ex}` (L2293): the odd double extension of an even pseudo-Euclidean
Novikov superalgebra `B` is nilpotent if and only if `B` is nilpotent. -/
theorem prop_nil_ex [CharZero K] {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ 0 form mul)
    (hAdm : IsOddAdmissibleEven ℬ form mul D ξ b₀ c₀) :
    IsNilpotentSuper (oddDoubleExtEvenMul ℬ form mul D ξ b₀ c₀) ↔ IsNilpotentSuper mul := by
  have hPN_A := theorem_double_ex2 hPN hAdm
  have ⟨hL_B, hLs_B⟩ := doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN
  let _ := decompositionDoubleExtGrading ℬ 1 1
  have ⟨hL_A, hLs_A⟩ := doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN_A
  have hDskew_b₀ : ∀ u : B, form b₀ (D u) = 0 := fun u ↦ by
    have h := (isSuperSkewEnd_iff.mp hAdm.skew_D).2 0 b₀ hAdm.b₀_mem u
    simp only [koszulSign_zero_right, one_smul, hAdm.D_b₀, map_zero, LinearMap.zero_apply] at h
    exact neg_eq_zero.mp h.symm
  have hD2 : ∀ u : B, D (D u) = 0 := fun u ↦ LinearMap.congr_fun hAdm.D_sq u
  refine oddDoubleExt_isNilpotentSuper_iff hL_B hLs_B hL_A hLs_A (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (oddDoubleExtEvenMul_e_left ℬ form mul D ξ b₀ c₀)
    (oddDoubleExtEvenMul_e_right ℬ form mul D ξ b₀ c₀) (fun x ↦ ?_)
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp [hAdm.D_b₀, hD2 x.2.1]
  · simp [hAdm.form_b₀_b₀, hDskew_b₀ x.2.1]

end OddDoubleExtEven

end Papers.arxiv_2605_20775
