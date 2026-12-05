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

public import Papers.arxiv_2605_20775.DoubleExtensionsEven

/-!
# Double Extensions of Odd Pseudo-Euclidean Novikov Superalgebras

Formalization of Section 4.3 (and odd-form admissibility from Section 6.2) of Saïd Benayadi,
Sofiane Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and
Properties* (`arXiv:2605.20775`):

- Even double extensions of odd pseudo-Euclidean Novikov superalgebras: Theorem `\ref{double-ex3}`
  (reusing `IsEvenAdmissible`, `evenDoubleExtMul`, and `isPseudoEuclideanNovikovSuper_evenDoubleExt`
  from `DoubleExtensionsEven`).
- Odd double extensions of odd pseudo-Euclidean Novikov superalgebras: Lemma `\ref{Lemma5}`,
  admissibility predicate `IsOddAdmissibleOdd` (Definition L3582), repaired Lemma `\ref{Lemma6}`,
  repaired Theorem `\ref{double-ex4}` (retaining the scalar parameter `λ : K` in
  `d • d = b₀ + λ e`), and Proposition `\ref{nil-ex2}`.

## Main declarations

- `Papers.arxiv_2605_20775.theorem_double_ex3`, `double_ex3_nilpotent_base`.
- `Papers.arxiv_2605_20775.lemma5_oddCentralExtOdd_iff`.
- `Papers.arxiv_2605_20775.IsOddAdmissibleOdd`, `oddDoubleExtOddTildeD`,
  `oddDoubleExtOddTildeXi`, `lemma6_oddSemiDirectOdd_iff`.
- `Papers.arxiv_2605_20775.oddDoubleExtOddMul`, `theorem_double_ex4`, `theorem_double_ex4_zero`,
  `prop_nil_ex2`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 4.3 (lines 2365–2552)
  and Section 6.2 (admissibility Definition, lines 3597–3608).

## Formalization Notes

- Lemma `\ref{Lemma6}` and Theorem `\ref{double-ex4}` (`Eq. \eqref{eq:claim6}` and
  `Eq. \eqref{Produit4}`, lines 2443–2538): System `\eqref{eq:claim6}` omits the Koszul sign
  `(-1)^|u|` in `D(u • v) = (-1)^|u| u • D(v)`, and `Eq. \eqref{Produit4}` drops the central term
  `+ λ e` from `d • d = b₀ + λ e` (present as `b̃₀ = b₀ + λ e` in L2421 and required by
  Theorem `\ref{central1}` / Corollary `\ref{start-abel2}` to realize `A_2^2`). Both repairs are
  formalized in `IsOddAdmissibleOdd`, `lemma6_oddSemiDirectOdd_iff`, `oddDoubleExtOddMul`, and
  `theorem_double_ex4` (with `theorem_double_ex4_zero` recovering the `λ = 0` specialization).
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Even double extension of odd pseudo-Euclidean Novikov superalgebras (`double-ex3`) -/

section EvenDoubleExtOdd

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B]

/-- Theorem `\ref{double-ex3}` (L2368): the even double extension of an odd pseudo-Euclidean
Novikov superalgebra `(B, •_B, ⟨·,·⟩_B)` by `V = K d` (even) and `Π(V*) = K e` (odd) via an even
admissible triple `(D, ξ, b₀)` is an odd pseudo-Euclidean Novikov superalgebra. -/
theorem theorem_double_ex3 [CharZero K] {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ 1 form mul)
    (hAdm : IsEvenAdmissible ℬ form mul D ξ b₀) :
    IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 0 1) 1 (doubleExtForm form 0 1)
      (evenDoubleExtMul form mul D ξ b₀) :=
  isPseudoEuclideanNovikovSuper_evenDoubleExt hPN hAdm

/-- If the even double extension of an odd pseudo-Euclidean Novikov superalgebra `B` is nilpotent,
then `B` is nilpotent. -/
theorem double_ex3_nilpotent_base {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B}
    {D ξ : B →ₗ[K] B} {b₀ : B}
    (hNil : IsNilpotentSuper (evenDoubleExtMul form mul D ξ b₀)) : IsNilpotentSuper mul :=
  remark_TT_nilpotent_of_evenDoubleExt hNil

end EvenDoubleExtOdd

/-! ### Odd double extension of odd pseudo-Euclidean Novikov superalgebras (Section 4.3) -/

section OddDoubleExtOdd

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B]

/-- Lemma `\ref{Lemma5}` (L2422): for an odd pseudo-Euclidean Novikov superalgebra `B` and an odd
map `ξ : B → B`, the central extension `(B ⊕ Π(V*), ⋄)` (`|e| = 0`) with
`μ(u, v) = -(-1)^|v| ⟨ξ u, v⟩_B` is a left-Leibniz `L`-superalgebra iff `ξ(u • v) = 0` and
`u • ξ(v) = (-1)^(|u||v|) v • ξ(u)`. -/
theorem lemma5_oddCentralExtOdd_iff [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B}
    {ξ : B →ₗ[K] B} (hPN : IsPseudoEuclideanNovikovSuper ℬ 1 form mul)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1) :
    (IsLeftLeibnizSuper (centralExtGrading ℬ 0) (centralExtMul mul (oddCentralForm ℬ form ξ)) ∧
      IsLSuper (centralExtGrading ℬ 0) (centralExtMul mul (oddCentralForm ℬ form ξ))) ↔
      ((∀ u v : B, ξ (mul u v) = 0) ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃u v : B⦄, u ∈ ℬ i → v ∈ ℬ j →
          mul u (ξ v) = koszulSign i j • mul v (ξ u)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [oddCentralForm_def]
  simpa [h11] using doubleExtCentral_isLeftLeibniz_and_isL_iff hPN hξ

/-- Odd admissibility of a quadruple `(D, ξ, b₀, c₀)` on an odd pseudo-Euclidean Novikov
superalgebra `(B, ℬ, form, mul)` (repaired System `\eqref{eq:claim6}` and Definition L3582):
includes the repaired Koszul sign `D(u • v) = (-1)^|u| u • D(v)` and expresses `ξ* ∘ ξ = 0`,
`b₀ ∈ ker ξ*`, and `c₀ ∈ ker ξ*` directly via `form` (equivalent to `superAdjoint` conditions via
`form_comp_eq_zero_iff_superAdjoint_comp` and `form_apply_eq_zero_iff_superAdjoint_eq_zero`). -/
structure IsOddAdmissibleOdd (ℬ : ZMod 2 → Submodule K B) (form : LinearMap.BilinForm K B)
    (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B) : Prop where
  /-- `D` is odd and `form`-antisymmetric. -/
  skew_D : IsSuperSkewEnd ℬ form 1 D
  /-- `ξ` is an odd linear endomorphism. -/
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
  /-- `D² = 0`. -/
  D_sq : D.comp D = 0
  /-- `⟨ξ u, ξ v⟩_B = 0` for all `u, v ∈ B` (equivalently `ξ* ∘ ξ = 0`). -/
  form_ξ_ξ : ∀ u v : B, form (ξ u) (ξ v) = 0
  /-- `ξ ∘ D = 0`. -/
  ξ_comp_D : ξ.comp D = 0
  /-- `L^•_{b₀} = 0`. -/
  leftMul_b₀ : ∀ v : B, mul b₀ v = 0
  /-- `R^•_{c₀} = 0` (`u • c₀ = 0` for all `u ∈ B`). -/
  rightMul_c₀ : ∀ u : B, mul u c₀ = 0
  /-- `b₀ ∈ ker ξ`. -/
  ξ_b₀ : ξ b₀ = 0
  /-- `b₀ ∈ ker ξ*` (`⟨ξ u, b₀⟩_B = 0` for all `u ∈ B`). -/
  form_ξ_b₀ : ∀ u : B, form (ξ u) b₀ = 0
  /-- `b₀ ∈ ker D`. -/
  D_b₀ : D b₀ = 0
  /-- `c₀ ∈ ker ξ*` (`⟨ξ u, c₀⟩_B = 0` for all `u ∈ B`). -/
  form_ξ_c₀ : ∀ u : B, form (ξ u) c₀ = 0
  /-- `c₀ ∈ ker D`. -/
  D_c₀ : D c₀ = 0

/-- Extended odd map `D̃(u + α e) = D u + ⟨b₀, u⟩_B e` (`Eq. \eqref{eq:double-tilde2}`). -/
def oddDoubleExtOddTildeD (form : LinearMap.BilinForm K B) (D : B →ₗ[K] B) (b₀ : B) :
    (B × K) →ₗ[K] (B × K) where
  toFun x := (D x.1, form b₀ x.1)
  map_add' _ _ := Prod.ext (map_add _ _ _) (by simp)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (by simp)

/-- Extended odd map `ξ̃(u + α e) = ξ u + ⟨c₀, u⟩_B e` (`Eq. \eqref{eq:double-tilde2}`). -/
def oddDoubleExtOddTildeXi (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) (c₀ : B) :
    (B × K) →ₗ[K] (B × K) :=
  oddDoubleExtEvenTildeXi form ξ c₀

@[simp] theorem oddDoubleExtOddTildeD_apply (form : LinearMap.BilinForm K B) (D : B →ₗ[K] B)
    (b₀ : B) (x : B × K) : oddDoubleExtOddTildeD form D b₀ x = (D x.1, form b₀ x.1) := by rfl

@[simp] theorem oddDoubleExtOddTildeXi_apply (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B)
    (c₀ : B) (x : B × K) : oddDoubleExtOddTildeXi form ξ c₀ x = (ξ x.1, form c₀ x.1) :=
  oddDoubleExtEvenTildeXi_apply form ξ c₀ x

private theorem isOddAdmissibleEven_iff_odd {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B}
    (hH : IsHomogeneousForm ℬ 1 form) :
    IsOddAdmissibleEven ℬ form mul D ξ b₀ c₀ ↔ IsOddAdmissibleOdd ℬ form mul D ξ b₀ c₀ :=
  ⟨fun h ↦
    { skew_D := h.skew_D, hom_ξ := h.hom_ξ, b₀_mem := h.b₀_mem, c₀_mem := h.c₀_mem
      ξ_mul := h.ξ_mul, mul_ξ_left := h.mul_ξ_left, mul_D_left := h.mul_D_left
      mul_ξ_comm := h.mul_ξ_comm, D_mul := h.D_mul, D_comp_ξ := h.D_comp_ξ
      ξ_sq := h.ξ_sq, D_sq := h.D_sq, form_ξ_ξ := h.form_ξ_ξ, ξ_comp_D := h.ξ_comp_D
      leftMul_b₀ := h.leftMul_b₀, rightMul_c₀ := h.rightMul_c₀, ξ_b₀ := h.ξ_b₀
      form_ξ_b₀ := h.form_ξ_b₀, D_b₀ := h.D_b₀, form_ξ_c₀ := h.form_ξ_c₀, D_c₀ := h.D_c₀ },
   fun h ↦
    { skew_D := h.skew_D, hom_ξ := h.hom_ξ, b₀_mem := h.b₀_mem, c₀_mem := h.c₀_mem
      ξ_mul := h.ξ_mul, mul_ξ_left := h.mul_ξ_left, mul_D_left := h.mul_D_left
      mul_ξ_comm := h.mul_ξ_comm, D_mul := h.D_mul, D_comp_ξ := h.D_comp_ξ
      ξ_sq := h.ξ_sq, form_ξ_ξ := h.form_ξ_ξ, ξ_comp_D := h.ξ_comp_D, D_sq := h.D_sq
      leftMul_b₀ := h.leftMul_b₀, rightMul_c₀ := h.rightMul_c₀, ξ_b₀ := h.ξ_b₀
      form_ξ_b₀ := h.form_ξ_b₀, D_b₀ := h.D_b₀, form_ξ_c₀ := h.form_ξ_c₀, D_c₀ := h.D_c₀
      form_b₀_c₀ := (isHomogeneousForm_iff.mp hH) 0 0 _ _ h.b₀_mem h.c₀_mem (by decide)
      form_b₀_b₀ := (isHomogeneousForm_iff.mp hH) 0 0 _ _ h.b₀_mem h.b₀_mem (by decide) }⟩

/-- Repaired Lemma `\ref{Lemma6}` (L2443): for any scalar `lam : K`, setting `b̃₀ = b₀ + lam e`,
`(K d, B ⊕ Π(V*), D̃, ξ̃, b̃₀)` (`|d| = 1`, `|e| = 0`, `B` odd) is an almost semi-direct product
context iff `(D, ξ, b₀, c₀)` satisfies `IsOddAdmissibleOdd`. -/
theorem lemma6_oddSemiDirectOdd_iff [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B}
    {D ξ : B →ₗ[K] B} {b₀ c₀ : B} (lam : K)
    (hPN : IsPseudoEuclideanNovikovSuper ℬ 1 form mul)
    (hD : IsSuperSkewEnd ℬ form 1 D) (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1)
    (hb₀ : b₀ ∈ ℬ 0) (hc₀ : c₀ ∈ ℬ 0) :
    IsAlmostSemiDirectContext (centralExtGrading ℬ 0) 1
      (centralExtMul mul (oddCentralForm ℬ form ξ))
      (oddDoubleExtOddTildeD form D b₀) (oddDoubleExtOddTildeXi form ξ c₀) (b₀, lam) 0 ↔
      IsOddAdmissibleOdd ℬ form mul D ξ b₀ c₀ := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hD_eq : oddDoubleExtOddTildeD form D b₀ = oddDoubleExtTildeD 1 form D b₀ := by
    ext x <;> simp [h11]
  have hξ_eq : oddDoubleExtOddTildeXi form ξ c₀ = oddDoubleExtEvenTildeXi form ξ c₀ := rfl
  have h0 : centralExtGrading ℬ 0 = centralExtGrading ℬ (1 + 1) := by rw [h11]
  have hH := (isPseudoEuclideanSuperspace_iff.mp ((isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN).1).1
  rw [hD_eq, hξ_eq, h0]
  exact (oddDoubleExtSemiDirect_iff lam hPN hD hξ hb₀ hc₀).trans (isOddAdmissibleEven_iff_odd hH)

/-- Repaired odd double-extension product (`Eq. \eqref{Produit4}` with central parameter `lam : K`)
on `K × B × K` for an odd base `B`: `d • d = b₀ + lam • e`. -/
def oddDoubleExtOddMul (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B)
    (b₀ c₀ : B) (lam : K) : (K × B × K) →ₗ[K] (K × B × K) →ₗ[K] (K × B × K) :=
  LinearMap.mk₂ K
    (fun x y ↦ (0, (x.1 * y.1) • b₀ + x.1 • D y.2.1 + y.1 • ξ x.2.1 + mul x.2.1 y.2.1,
      x.1 * y.1 * lam + x.1 * form b₀ y.2.1 + y.1 * form c₀ x.2.1 -
        form (ξ x.2.1) (parityInvolution ℬ y.2.1)))
    (fun _ _ _ ↦ Prod.ext (by simp) (Prod.ext
      (by simp only [Prod.fst_add, Prod.snd_add, add_mul, add_smul, map_add,
        LinearMap.add_apply, smul_add]; abel)
      (by simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add, map_add,
        LinearMap.add_apply]; ring)))
    (fun r x y ↦ Prod.ext (by simp) (Prod.ext
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc, mul_smul, map_smul,
        LinearMap.smul_apply, smul_add, smul_comm r y.1])
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul,
        LinearMap.smul_apply]; ring)))
    (fun _ _ _ ↦ Prod.ext (by simp) (Prod.ext
      (by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_smul, map_add, smul_add]; abel)
      (by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]; ring)))
    (fun r x y ↦ Prod.ext (by simp) (Prod.ext
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm x.1 r y.1, mul_smul,
        map_smul, smul_add, smul_comm x.1 r])
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul]; ring)))

@[simp] theorem oddDoubleExtOddMul_apply (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B)
    (b₀ c₀ : B) (lam : K) (x y : K × B × K) :
    oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam x y =
      (0, (x.1 * y.1) • b₀ + x.1 • D y.2.1 + y.1 • ξ x.2.1 + mul x.2.1 y.2.1,
        x.1 * y.1 * lam + x.1 * form b₀ y.2.1 + y.1 * form c₀ x.2.1 -
          form (ξ x.2.1) (parityInvolution ℬ y.2.1)) := by rfl

theorem oddDoubleExtOddMul_e_left (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B)
    (b₀ c₀ : B) (lam : K) (x : K × B × K) :
    oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam doubleExtE x = 0 := by ext <;> simp

theorem oddDoubleExtOddMul_e_right (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B)
    (b₀ c₀ : B) (lam : K) (x : K × B × K) :
    oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam x doubleExtE = 0 := by ext <;> simp

theorem oddDoubleExtOddMul_d_d (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B)
    (b₀ c₀ : B) (lam : K) :
    oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam doubleExtD doubleExtD = (0, b₀, lam) := by
  ext <;> simp

theorem oddDoubleExtOddMul_d_inlB (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B)
    (b₀ c₀ : B) (lam : K) (u : B) :
    oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam doubleExtD (doubleExtInlB u) =
      (0, D u, form b₀ u) := by ext <;> simp

theorem oddDoubleExtOddMul_inlB_d (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B)
    (b₀ c₀ : B) (lam : K) (u : B) :
    oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam (doubleExtInlB u) doubleExtD =
      (0, ξ u, form c₀ u) := by ext <;> simp

/-- Repaired Theorem `\ref{double-ex4}` (L2507): for any odd pseudo-Euclidean Novikov superalgebra
`(B, •_B, ⟨·,·⟩_B)`, any repaired odd admissible quadruple `(D, ξ, b₀, c₀)`, and any scalar
`lam : K`, the odd double extension with `d • d = b₀ + lam e` is an odd pseudo-Euclidean Novikov
superalgebra. -/
theorem theorem_double_ex4 [CharZero K] {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B}
    {b₀ c₀ : B} (lam : K) (hPN : IsPseudoEuclideanNovikovSuper ℬ 1 form mul)
    (hAdm : IsOddAdmissibleOdd ℬ form mul D ξ b₀ c₀) :
    IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 0) 1 (doubleExtForm form 1 0)
      (oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hH := (isPseudoEuclideanSuperspace_iff.mp ((isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN).1).1
  have hAdm' := (isOddAdmissibleEven_iff_odd hH).mpr hAdm
  have hMul : oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam =
      almostSemiDirectMul (centralExtMul mul (oddCentralForm ℬ form ξ))
        (oddDoubleExtTildeD 1 form D b₀) (oddDoubleExtEvenTildeXi form ξ c₀) (b₀, lam) 0 := by
    ext x y <;> simp [h11, sub_eq_add_neg]
  have hres :=
    isPseudoEuclideanNovikovSuper_oddDoubleExt lam (fun h ↦ absurd h (by decide)) hPN hAdm'
  rwa [h11, ← hMul] at hres

/-- Specialization of Theorem `\ref{double-ex4}` at `lam = 0` (`d • d = b₀`). -/
theorem theorem_double_ex4_zero [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B}
    {D ξ : B →ₗ[K] B} {b₀ c₀ : B} (hPN : IsPseudoEuclideanNovikovSuper ℬ 1 form mul)
    (hAdm : IsOddAdmissibleOdd ℬ form mul D ξ b₀ c₀) :
    IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 0) 1 (doubleExtForm form 1 0)
      (oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ 0) :=
  theorem_double_ex4 0 hPN hAdm

/-- Proposition `\ref{nil-ex2}` (L2540, generalized to any central parameter `lam : K`): the odd
double extension of an odd pseudo-Euclidean Novikov superalgebra `B` is nilpotent if and only if
`B` is nilpotent. -/
theorem prop_nil_ex2 [CharZero K] {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B} {D ξ : B →ₗ[K] B}
    {b₀ c₀ : B} (lam : K) (hPN : IsPseudoEuclideanNovikovSuper ℬ 1 form mul)
    (hAdm : IsOddAdmissibleOdd ℬ form mul D ξ b₀ c₀) :
    IsNilpotentSuper (oddDoubleExtOddMul ℬ form mul D ξ b₀ c₀ lam) ↔ IsNilpotentSuper mul := by
  have hPN_A := theorem_double_ex4 lam hPN hAdm
  have ⟨hL_B, hLs_B⟩ := doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN
  let _ := decompositionDoubleExtGrading ℬ 1 0
  have ⟨hL_A, hLs_A⟩ := doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN_A
  have hH_B :=
    (isPseudoEuclideanSuperspace_iff.mp ((isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN).1).1
  have hDskew_b₀ : ∀ u : B, form b₀ (D u) = 0 := fun u ↦ by
    have h := (isSuperSkewEnd_iff.mp hAdm.skew_D).2 0 b₀ hAdm.b₀_mem u
    simp only [koszulSign_zero_right, one_smul, hAdm.D_b₀, map_zero, LinearMap.zero_apply] at h
    exact neg_eq_zero.mp h.symm
  have hD2 : ∀ u : B, D (D u) = 0 := fun u ↦ LinearMap.congr_fun hAdm.D_sq u
  refine oddDoubleExt_isNilpotentSuper_iff hL_B hLs_B hL_A hLs_A (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ by simp) (oddDoubleExtOddMul_e_left ℬ form mul D ξ b₀ c₀ lam)
    (oddDoubleExtOddMul_e_right ℬ form mul D ξ b₀ c₀ lam) (fun x ↦ ?_)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [hAdm.D_b₀, hD2 x.2.1]
  · simp [(isHomogeneousForm_iff.mp hH_B) 0 0 _ _ hAdm.b₀_mem hAdm.b₀_mem (by decide),
      hDskew_b₀ x.2.1]

end OddDoubleExtOdd

end Papers.arxiv_2605_20775
